/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Block345UpperMerge08Part0000

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

section
namespace EN.Certificate.ReplayResidualRows.BlockSource345



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms := EN.Certificate.ReplayVerifiedBlock.Block345.terms
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block345UpperMerge08Part0000.rows

open EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345

/- Expand the ordered rows in consecutive ranges before assembling the merge tree. -/
private theorem partitionFrom336 :
    termSlice 336 3 (by decide) =
    termSlice 336 1 (by decide) ++
    (termSlice 337 1 (by decide) ++
    (termSlice 338 1 (by decide))) := by
  rw [termSlice_append 336 1 2 (by decide),
    termSlice_append 337 1 1 (by decide)]

private theorem partitionFrom280 :
    termSlice 280 59 (by decide) =
    termSlice 280 1 (by decide) ++
    (termSlice 281 1 (by decide) ++
    (termSlice 282 1 (by decide) ++
    (termSlice 283 1 (by decide) ++
    (termSlice 284 1 (by decide) ++
    (termSlice 285 1 (by decide) ++
    (termSlice 286 1 (by decide) ++
    (termSlice 287 1 (by decide) ++
    (termSlice 288 1 (by decide) ++
    (termSlice 289 1 (by decide) ++
    (termSlice 290 1 (by decide) ++
    (termSlice 291 1 (by decide) ++
    (termSlice 292 1 (by decide) ++
    (termSlice 293 1 (by decide) ++
    (termSlice 294 1 (by decide) ++
    (termSlice 295 1 (by decide) ++
    (termSlice 296 1 (by decide) ++
    (termSlice 297 1 (by decide) ++
    (termSlice 298 1 (by decide) ++
    (termSlice 299 1 (by decide) ++
    (termSlice 300 1 (by decide) ++
    (termSlice 301 1 (by decide) ++
    (termSlice 302 1 (by decide) ++
    (termSlice 303 1 (by decide) ++
    (termSlice 304 1 (by decide) ++
    (termSlice 305 1 (by decide) ++
    (termSlice 306 1 (by decide) ++
    (termSlice 307 1 (by decide) ++
    (termSlice 308 1 (by decide) ++
    (termSlice 309 1 (by decide) ++
    (termSlice 310 1 (by decide) ++
    (termSlice 311 1 (by decide) ++
    (termSlice 312 1 (by decide) ++
    (termSlice 313 1 (by decide) ++
    (termSlice 314 1 (by decide) ++
    (termSlice 315 1 (by decide) ++
    (termSlice 316 1 (by decide) ++
    (termSlice 317 1 (by decide) ++
    (termSlice 318 1 (by decide) ++
    (termSlice 319 1 (by decide) ++
    (termSlice 320 1 (by decide) ++
    (termSlice 321 1 (by decide) ++
    (termSlice 322 1 (by decide) ++
    (termSlice 323 1 (by decide) ++
    (termSlice 324 1 (by decide) ++
    (termSlice 325 1 (by decide) ++
    (termSlice 326 1 (by decide) ++
    (termSlice 327 1 (by decide) ++
    (termSlice 328 1 (by decide) ++
    (termSlice 329 1 (by decide) ++
    (termSlice 330 1 (by decide) ++
    (termSlice 331 1 (by decide) ++
    (termSlice 332 1 (by decide) ++
    (termSlice 333 1 (by decide) ++
    (termSlice 334 1 (by decide) ++
    (termSlice 335 1 (by decide) ++
    (termSlice 336 1 (by decide) ++
    (termSlice 337 1 (by decide) ++
    (termSlice 338 1 (by decide))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) := by
  rw [termSlice_append 280 1 58 (by decide),
    termSlice_append 281 1 57 (by decide),
    termSlice_append 282 1 56 (by decide),
    termSlice_append 283 1 55 (by decide),
    termSlice_append 284 1 54 (by decide),
    termSlice_append 285 1 53 (by decide),
    termSlice_append 286 1 52 (by decide),
    termSlice_append 287 1 51 (by decide),
    termSlice_append 288 1 50 (by decide),
    termSlice_append 289 1 49 (by decide),
    termSlice_append 290 1 48 (by decide),
    termSlice_append 291 1 47 (by decide),
    termSlice_append 292 1 46 (by decide),
    termSlice_append 293 1 45 (by decide),
    termSlice_append 294 1 44 (by decide),
    termSlice_append 295 1 43 (by decide),
    termSlice_append 296 1 42 (by decide),
    termSlice_append 297 1 41 (by decide),
    termSlice_append 298 1 40 (by decide),
    termSlice_append 299 1 39 (by decide),
    termSlice_append 300 1 38 (by decide),
    termSlice_append 301 1 37 (by decide),
    termSlice_append 302 1 36 (by decide),
    termSlice_append 303 1 35 (by decide),
    termSlice_append 304 1 34 (by decide),
    termSlice_append 305 1 33 (by decide),
    termSlice_append 306 1 32 (by decide),
    termSlice_append 307 1 31 (by decide),
    termSlice_append 308 1 30 (by decide),
    termSlice_append 309 1 29 (by decide),
    termSlice_append 310 1 28 (by decide),
    termSlice_append 311 1 27 (by decide),
    termSlice_append 312 1 26 (by decide),
    termSlice_append 313 1 25 (by decide),
    termSlice_append 314 1 24 (by decide),
    termSlice_append 315 1 23 (by decide),
    termSlice_append 316 1 22 (by decide),
    termSlice_append 317 1 21 (by decide),
    termSlice_append 318 1 20 (by decide),
    termSlice_append 319 1 19 (by decide),
    termSlice_append 320 1 18 (by decide),
    termSlice_append 321 1 17 (by decide),
    termSlice_append 322 1 16 (by decide),
    termSlice_append 323 1 15 (by decide),
    termSlice_append 324 1 14 (by decide),
    termSlice_append 325 1 13 (by decide),
    termSlice_append 326 1 12 (by decide),
    termSlice_append 327 1 11 (by decide),
    termSlice_append 328 1 10 (by decide),
    termSlice_append 329 1 9 (by decide),
    termSlice_append 330 1 8 (by decide),
    termSlice_append 331 1 7 (by decide),
    termSlice_append 332 1 6 (by decide),
    termSlice_append 333 1 5 (by decide),
    termSlice_append 334 1 4 (by decide),
    termSlice_append 335 1 3 (by decide),
    partitionFrom336]

private theorem partitionFrom224 :
    termSlice 224 115 (by decide) =
    termSlice 224 1 (by decide) ++
    (termSlice 225 1 (by decide) ++
    (termSlice 226 1 (by decide) ++
    (termSlice 227 1 (by decide) ++
    (termSlice 228 1 (by decide) ++
    (termSlice 229 1 (by decide) ++
    (termSlice 230 1 (by decide) ++
    (termSlice 231 1 (by decide) ++
    (termSlice 232 1 (by decide) ++
    (termSlice 233 1 (by decide) ++
    (termSlice 234 1 (by decide) ++
    (termSlice 235 1 (by decide) ++
    (termSlice 236 1 (by decide) ++
    (termSlice 237 1 (by decide) ++
    (termSlice 238 1 (by decide) ++
    (termSlice 239 1 (by decide) ++
    (termSlice 240 1 (by decide) ++
    (termSlice 241 1 (by decide) ++
    (termSlice 242 1 (by decide) ++
    (termSlice 243 1 (by decide) ++
    (termSlice 244 1 (by decide) ++
    (termSlice 245 1 (by decide) ++
    (termSlice 246 1 (by decide) ++
    (termSlice 247 1 (by decide) ++
    (termSlice 248 1 (by decide) ++
    (termSlice 249 1 (by decide) ++
    (termSlice 250 1 (by decide) ++
    (termSlice 251 1 (by decide) ++
    (termSlice 252 1 (by decide) ++
    (termSlice 253 1 (by decide) ++
    (termSlice 254 1 (by decide) ++
    (termSlice 255 1 (by decide) ++
    (termSlice 256 1 (by decide) ++
    (termSlice 257 1 (by decide) ++
    (termSlice 258 1 (by decide) ++
    (termSlice 259 1 (by decide) ++
    (termSlice 260 1 (by decide) ++
    (termSlice 261 1 (by decide) ++
    (termSlice 262 1 (by decide) ++
    (termSlice 263 1 (by decide) ++
    (termSlice 264 1 (by decide) ++
    (termSlice 265 1 (by decide) ++
    (termSlice 266 1 (by decide) ++
    (termSlice 267 1 (by decide) ++
    (termSlice 268 1 (by decide) ++
    (termSlice 269 1 (by decide) ++
    (termSlice 270 1 (by decide) ++
    (termSlice 271 1 (by decide) ++
    (termSlice 272 1 (by decide) ++
    (termSlice 273 1 (by decide) ++
    (termSlice 274 1 (by decide) ++
    (termSlice 275 1 (by decide) ++
    (termSlice 276 1 (by decide) ++
    (termSlice 277 1 (by decide) ++
    (termSlice 278 1 (by decide) ++
    (termSlice 279 1 (by decide) ++
    (termSlice 280 1 (by decide) ++
    (termSlice 281 1 (by decide) ++
    (termSlice 282 1 (by decide) ++
    (termSlice 283 1 (by decide) ++
    (termSlice 284 1 (by decide) ++
    (termSlice 285 1 (by decide) ++
    (termSlice 286 1 (by decide) ++
    (termSlice 287 1 (by decide) ++
    (termSlice 288 1 (by decide) ++
    (termSlice 289 1 (by decide) ++
    (termSlice 290 1 (by decide) ++
    (termSlice 291 1 (by decide) ++
    (termSlice 292 1 (by decide) ++
    (termSlice 293 1 (by decide) ++
    (termSlice 294 1 (by decide) ++
    (termSlice 295 1 (by decide) ++
    (termSlice 296 1 (by decide) ++
    (termSlice 297 1 (by decide) ++
    (termSlice 298 1 (by decide) ++
    (termSlice 299 1 (by decide) ++
    (termSlice 300 1 (by decide) ++
    (termSlice 301 1 (by decide) ++
    (termSlice 302 1 (by decide) ++
    (termSlice 303 1 (by decide) ++
    (termSlice 304 1 (by decide) ++
    (termSlice 305 1 (by decide) ++
    (termSlice 306 1 (by decide) ++
    (termSlice 307 1 (by decide) ++
    (termSlice 308 1 (by decide) ++
    (termSlice 309 1 (by decide) ++
    (termSlice 310 1 (by decide) ++
    (termSlice 311 1 (by decide) ++
    (termSlice 312 1 (by decide) ++
    (termSlice 313 1 (by decide) ++
    (termSlice 314 1 (by decide) ++
    (termSlice 315 1 (by decide) ++
    (termSlice 316 1 (by decide) ++
    (termSlice 317 1 (by decide) ++
    (termSlice 318 1 (by decide) ++
    (termSlice 319 1 (by decide) ++
    (termSlice 320 1 (by decide) ++
    (termSlice 321 1 (by decide) ++
    (termSlice 322 1 (by decide) ++
    (termSlice 323 1 (by decide) ++
    (termSlice 324 1 (by decide) ++
    (termSlice 325 1 (by decide) ++
    (termSlice 326 1 (by decide) ++
    (termSlice 327 1 (by decide) ++
    (termSlice 328 1 (by decide) ++
    (termSlice 329 1 (by decide) ++
    (termSlice 330 1 (by decide) ++
    (termSlice 331 1 (by decide) ++
    (termSlice 332 1 (by decide) ++
    (termSlice 333 1 (by decide) ++
    (termSlice 334 1 (by decide) ++
    (termSlice 335 1 (by decide) ++
    (termSlice 336 1 (by decide) ++
    (termSlice 337 1 (by decide) ++
    (termSlice 338 1 (by decide)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
      )))))))))))))))))))))))))))))))))))))))))))))))))) := by
  rw [termSlice_append 224 1 114 (by decide),
    termSlice_append 225 1 113 (by decide),
    termSlice_append 226 1 112 (by decide),
    termSlice_append 227 1 111 (by decide),
    termSlice_append 228 1 110 (by decide),
    termSlice_append 229 1 109 (by decide),
    termSlice_append 230 1 108 (by decide),
    termSlice_append 231 1 107 (by decide),
    termSlice_append 232 1 106 (by decide),
    termSlice_append 233 1 105 (by decide),
    termSlice_append 234 1 104 (by decide),
    termSlice_append 235 1 103 (by decide),
    termSlice_append 236 1 102 (by decide),
    termSlice_append 237 1 101 (by decide),
    termSlice_append 238 1 100 (by decide),
    termSlice_append 239 1 99 (by decide),
    termSlice_append 240 1 98 (by decide),
    termSlice_append 241 1 97 (by decide),
    termSlice_append 242 1 96 (by decide),
    termSlice_append 243 1 95 (by decide),
    termSlice_append 244 1 94 (by decide),
    termSlice_append 245 1 93 (by decide),
    termSlice_append 246 1 92 (by decide),
    termSlice_append 247 1 91 (by decide),
    termSlice_append 248 1 90 (by decide),
    termSlice_append 249 1 89 (by decide),
    termSlice_append 250 1 88 (by decide),
    termSlice_append 251 1 87 (by decide),
    termSlice_append 252 1 86 (by decide),
    termSlice_append 253 1 85 (by decide),
    termSlice_append 254 1 84 (by decide),
    termSlice_append 255 1 83 (by decide),
    termSlice_append 256 1 82 (by decide),
    termSlice_append 257 1 81 (by decide),
    termSlice_append 258 1 80 (by decide),
    termSlice_append 259 1 79 (by decide),
    termSlice_append 260 1 78 (by decide),
    termSlice_append 261 1 77 (by decide),
    termSlice_append 262 1 76 (by decide),
    termSlice_append 263 1 75 (by decide),
    termSlice_append 264 1 74 (by decide),
    termSlice_append 265 1 73 (by decide),
    termSlice_append 266 1 72 (by decide),
    termSlice_append 267 1 71 (by decide),
    termSlice_append 268 1 70 (by decide),
    termSlice_append 269 1 69 (by decide),
    termSlice_append 270 1 68 (by decide),
    termSlice_append 271 1 67 (by decide),
    termSlice_append 272 1 66 (by decide),
    termSlice_append 273 1 65 (by decide),
    termSlice_append 274 1 64 (by decide),
    termSlice_append 275 1 63 (by decide),
    termSlice_append 276 1 62 (by decide),
    termSlice_append 277 1 61 (by decide),
    termSlice_append 278 1 60 (by decide),
    termSlice_append 279 1 59 (by decide),
    partitionFrom280]

private theorem partitionFrom168 :
    termSlice 168 171 (by decide) =
    termSlice 168 1 (by decide) ++
    (termSlice 169 1 (by decide) ++
    (termSlice 170 1 (by decide) ++
    (termSlice 171 1 (by decide) ++
    (termSlice 172 1 (by decide) ++
    (termSlice 173 1 (by decide) ++
    (termSlice 174 1 (by decide) ++
    (termSlice 175 1 (by decide) ++
    (termSlice 176 1 (by decide) ++
    (termSlice 177 1 (by decide) ++
    (termSlice 178 1 (by decide) ++
    (termSlice 179 1 (by decide) ++
    (termSlice 180 1 (by decide) ++
    (termSlice 181 1 (by decide) ++
    (termSlice 182 1 (by decide) ++
    (termSlice 183 1 (by decide) ++
    (termSlice 184 1 (by decide) ++
    (termSlice 185 1 (by decide) ++
    (termSlice 186 1 (by decide) ++
    (termSlice 187 1 (by decide) ++
    (termSlice 188 1 (by decide) ++
    (termSlice 189 1 (by decide) ++
    (termSlice 190 1 (by decide) ++
    (termSlice 191 1 (by decide) ++
    (termSlice 192 1 (by decide) ++
    (termSlice 193 1 (by decide) ++
    (termSlice 194 1 (by decide) ++
    (termSlice 195 1 (by decide) ++
    (termSlice 196 1 (by decide) ++
    (termSlice 197 1 (by decide) ++
    (termSlice 198 1 (by decide) ++
    (termSlice 199 1 (by decide) ++
    (termSlice 200 1 (by decide) ++
    (termSlice 201 1 (by decide) ++
    (termSlice 202 1 (by decide) ++
    (termSlice 203 1 (by decide) ++
    (termSlice 204 1 (by decide) ++
    (termSlice 205 1 (by decide) ++
    (termSlice 206 1 (by decide) ++
    (termSlice 207 1 (by decide) ++
    (termSlice 208 1 (by decide) ++
    (termSlice 209 1 (by decide) ++
    (termSlice 210 1 (by decide) ++
    (termSlice 211 1 (by decide) ++
    (termSlice 212 1 (by decide) ++
    (termSlice 213 1 (by decide) ++
    (termSlice 214 1 (by decide) ++
    (termSlice 215 1 (by decide) ++
    (termSlice 216 1 (by decide) ++
    (termSlice 217 1 (by decide) ++
    (termSlice 218 1 (by decide) ++
    (termSlice 219 1 (by decide) ++
    (termSlice 220 1 (by decide) ++
    (termSlice 221 1 (by decide) ++
    (termSlice 222 1 (by decide) ++
    (termSlice 223 1 (by decide) ++
    (termSlice 224 1 (by decide) ++
    (termSlice 225 1 (by decide) ++
    (termSlice 226 1 (by decide) ++
    (termSlice 227 1 (by decide) ++
    (termSlice 228 1 (by decide) ++
    (termSlice 229 1 (by decide) ++
    (termSlice 230 1 (by decide) ++
    (termSlice 231 1 (by decide) ++
    (termSlice 232 1 (by decide) ++
    (termSlice 233 1 (by decide) ++
    (termSlice 234 1 (by decide) ++
    (termSlice 235 1 (by decide) ++
    (termSlice 236 1 (by decide) ++
    (termSlice 237 1 (by decide) ++
    (termSlice 238 1 (by decide) ++
    (termSlice 239 1 (by decide) ++
    (termSlice 240 1 (by decide) ++
    (termSlice 241 1 (by decide) ++
    (termSlice 242 1 (by decide) ++
    (termSlice 243 1 (by decide) ++
    (termSlice 244 1 (by decide) ++
    (termSlice 245 1 (by decide) ++
    (termSlice 246 1 (by decide) ++
    (termSlice 247 1 (by decide) ++
    (termSlice 248 1 (by decide) ++
    (termSlice 249 1 (by decide) ++
    (termSlice 250 1 (by decide) ++
    (termSlice 251 1 (by decide) ++
    (termSlice 252 1 (by decide) ++
    (termSlice 253 1 (by decide) ++
    (termSlice 254 1 (by decide) ++
    (termSlice 255 1 (by decide) ++
    (termSlice 256 1 (by decide) ++
    (termSlice 257 1 (by decide) ++
    (termSlice 258 1 (by decide) ++
    (termSlice 259 1 (by decide) ++
    (termSlice 260 1 (by decide) ++
    (termSlice 261 1 (by decide) ++
    (termSlice 262 1 (by decide) ++
    (termSlice 263 1 (by decide) ++
    (termSlice 264 1 (by decide) ++
    (termSlice 265 1 (by decide) ++
    (termSlice 266 1 (by decide) ++
    (termSlice 267 1 (by decide) ++
    (termSlice 268 1 (by decide) ++
    (termSlice 269 1 (by decide) ++
    (termSlice 270 1 (by decide) ++
    (termSlice 271 1 (by decide) ++
    (termSlice 272 1 (by decide) ++
    (termSlice 273 1 (by decide) ++
    (termSlice 274 1 (by decide) ++
    (termSlice 275 1 (by decide) ++
    (termSlice 276 1 (by decide) ++
    (termSlice 277 1 (by decide) ++
    (termSlice 278 1 (by decide) ++
    (termSlice 279 1 (by decide) ++
    (termSlice 280 1 (by decide) ++
    (termSlice 281 1 (by decide) ++
    (termSlice 282 1 (by decide) ++
    (termSlice 283 1 (by decide) ++
    (termSlice 284 1 (by decide) ++
    (termSlice 285 1 (by decide) ++
    (termSlice 286 1 (by decide) ++
    (termSlice 287 1 (by decide) ++
    (termSlice 288 1 (by decide) ++
    (termSlice 289 1 (by decide) ++
    (termSlice 290 1 (by decide) ++
    (termSlice 291 1 (by decide) ++
    (termSlice 292 1 (by decide) ++
    (termSlice 293 1 (by decide) ++
    (termSlice 294 1 (by decide) ++
    (termSlice 295 1 (by decide) ++
    (termSlice 296 1 (by decide) ++
    (termSlice 297 1 (by decide) ++
    (termSlice 298 1 (by decide) ++
    (termSlice 299 1 (by decide) ++
    (termSlice 300 1 (by decide) ++
    (termSlice 301 1 (by decide) ++
    (termSlice 302 1 (by decide) ++
    (termSlice 303 1 (by decide) ++
    (termSlice 304 1 (by decide) ++
    (termSlice 305 1 (by decide) ++
    (termSlice 306 1 (by decide) ++
    (termSlice 307 1 (by decide) ++
    (termSlice 308 1 (by decide) ++
    (termSlice 309 1 (by decide) ++
    (termSlice 310 1 (by decide) ++
    (termSlice 311 1 (by decide) ++
    (termSlice 312 1 (by decide) ++
    (termSlice 313 1 (by decide) ++
    (termSlice 314 1 (by decide) ++
    (termSlice 315 1 (by decide) ++
    (termSlice 316 1 (by decide) ++
    (termSlice 317 1 (by decide) ++
    (termSlice 318 1 (by decide) ++
    (termSlice 319 1 (by decide) ++
    (termSlice 320 1 (by decide) ++
    (termSlice 321 1 (by decide) ++
    (termSlice 322 1 (by decide) ++
    (termSlice 323 1 (by decide) ++
    (termSlice 324 1 (by decide) ++
    (termSlice 325 1 (by decide) ++
    (termSlice 326 1 (by decide) ++
    (termSlice 327 1 (by decide) ++
    (termSlice 328 1 (by decide) ++
    (termSlice 329 1 (by decide) ++
    (termSlice 330 1 (by decide) ++
    (termSlice 331 1 (by decide) ++
    (termSlice 332 1 (by decide) ++
    (termSlice 333 1 (by decide) ++
    (termSlice 334 1 (by decide) ++
    (termSlice 335 1 (by decide) ++
    (termSlice 336 1 (by decide) ++
    (termSlice 337 1 (by decide) ++
    (termSlice 338 1 (by decide)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
      ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
      )))))))))))))))))))) := by
  rw [termSlice_append 168 1 170 (by decide),
    termSlice_append 169 1 169 (by decide),
    termSlice_append 170 1 168 (by decide),
    termSlice_append 171 1 167 (by decide),
    termSlice_append 172 1 166 (by decide),
    termSlice_append 173 1 165 (by decide),
    termSlice_append 174 1 164 (by decide),
    termSlice_append 175 1 163 (by decide),
    termSlice_append 176 1 162 (by decide),
    termSlice_append 177 1 161 (by decide),
    termSlice_append 178 1 160 (by decide),
    termSlice_append 179 1 159 (by decide),
    termSlice_append 180 1 158 (by decide),
    termSlice_append 181 1 157 (by decide),
    termSlice_append 182 1 156 (by decide),
    termSlice_append 183 1 155 (by decide),
    termSlice_append 184 1 154 (by decide),
    termSlice_append 185 1 153 (by decide),
    termSlice_append 186 1 152 (by decide),
    termSlice_append 187 1 151 (by decide),
    termSlice_append 188 1 150 (by decide),
    termSlice_append 189 1 149 (by decide),
    termSlice_append 190 1 148 (by decide),
    termSlice_append 191 1 147 (by decide),
    termSlice_append 192 1 146 (by decide),
    termSlice_append 193 1 145 (by decide),
    termSlice_append 194 1 144 (by decide),
    termSlice_append 195 1 143 (by decide),
    termSlice_append 196 1 142 (by decide),
    termSlice_append 197 1 141 (by decide),
    termSlice_append 198 1 140 (by decide),
    termSlice_append 199 1 139 (by decide),
    termSlice_append 200 1 138 (by decide),
    termSlice_append 201 1 137 (by decide),
    termSlice_append 202 1 136 (by decide),
    termSlice_append 203 1 135 (by decide),
    termSlice_append 204 1 134 (by decide),
    termSlice_append 205 1 133 (by decide),
    termSlice_append 206 1 132 (by decide),
    termSlice_append 207 1 131 (by decide),
    termSlice_append 208 1 130 (by decide),
    termSlice_append 209 1 129 (by decide),
    termSlice_append 210 1 128 (by decide),
    termSlice_append 211 1 127 (by decide),
    termSlice_append 212 1 126 (by decide),
    termSlice_append 213 1 125 (by decide),
    termSlice_append 214 1 124 (by decide),
    termSlice_append 215 1 123 (by decide),
    termSlice_append 216 1 122 (by decide),
    termSlice_append 217 1 121 (by decide),
    termSlice_append 218 1 120 (by decide),
    termSlice_append 219 1 119 (by decide),
    termSlice_append 220 1 118 (by decide),
    termSlice_append 221 1 117 (by decide),
    termSlice_append 222 1 116 (by decide),
    termSlice_append 223 1 115 (by decide),
    partitionFrom224]

private theorem partitionFrom112 :
    termSlice 112 227 (by decide) =
    termSlice 112 1 (by decide) ++
    (termSlice 113 1 (by decide) ++
    (termSlice 114 1 (by decide) ++
    (termSlice 115 1 (by decide) ++
    (termSlice 116 1 (by decide) ++
    (termSlice 117 1 (by decide) ++
    (termSlice 118 1 (by decide) ++
    (termSlice 119 1 (by decide) ++
    (termSlice 120 1 (by decide) ++
    (termSlice 121 1 (by decide) ++
    (termSlice 122 1 (by decide) ++
    (termSlice 123 1 (by decide) ++
    (termSlice 124 1 (by decide) ++
    (termSlice 125 1 (by decide) ++
    (termSlice 126 1 (by decide) ++
    (termSlice 127 1 (by decide) ++
    (termSlice 128 1 (by decide) ++
    (termSlice 129 1 (by decide) ++
    (termSlice 130 1 (by decide) ++
    (termSlice 131 1 (by decide) ++
    (termSlice 132 1 (by decide) ++
    (termSlice 133 1 (by decide) ++
    (termSlice 134 1 (by decide) ++
    (termSlice 135 1 (by decide) ++
    (termSlice 136 1 (by decide) ++
    (termSlice 137 1 (by decide) ++
    (termSlice 138 1 (by decide) ++
    (termSlice 139 1 (by decide) ++
    (termSlice 140 1 (by decide) ++
    (termSlice 141 1 (by decide) ++
    (termSlice 142 1 (by decide) ++
    (termSlice 143 1 (by decide) ++
    (termSlice 144 1 (by decide) ++
    (termSlice 145 1 (by decide) ++
    (termSlice 146 1 (by decide) ++
    (termSlice 147 1 (by decide) ++
    (termSlice 148 1 (by decide) ++
    (termSlice 149 1 (by decide) ++
    (termSlice 150 1 (by decide) ++
    (termSlice 151 1 (by decide) ++
    (termSlice 152 1 (by decide) ++
    (termSlice 153 1 (by decide) ++
    (termSlice 154 1 (by decide) ++
    (termSlice 155 1 (by decide) ++
    (termSlice 156 1 (by decide) ++
    (termSlice 157 1 (by decide) ++
    (termSlice 158 1 (by decide) ++
    (termSlice 159 1 (by decide) ++
    (termSlice 160 1 (by decide) ++
    (termSlice 161 1 (by decide) ++
    (termSlice 162 1 (by decide) ++
    (termSlice 163 1 (by decide) ++
    (termSlice 164 1 (by decide) ++
    (termSlice 165 1 (by decide) ++
    (termSlice 166 1 (by decide) ++
    (termSlice 167 1 (by decide) ++
    (termSlice 168 1 (by decide) ++
    (termSlice 169 1 (by decide) ++
    (termSlice 170 1 (by decide) ++
    (termSlice 171 1 (by decide) ++
    (termSlice 172 1 (by decide) ++
    (termSlice 173 1 (by decide) ++
    (termSlice 174 1 (by decide) ++
    (termSlice 175 1 (by decide) ++
    (termSlice 176 1 (by decide) ++
    (termSlice 177 1 (by decide) ++
    (termSlice 178 1 (by decide) ++
    (termSlice 179 1 (by decide) ++
    (termSlice 180 1 (by decide) ++
    (termSlice 181 1 (by decide) ++
    (termSlice 182 1 (by decide) ++
    (termSlice 183 1 (by decide) ++
    (termSlice 184 1 (by decide) ++
    (termSlice 185 1 (by decide) ++
    (termSlice 186 1 (by decide) ++
    (termSlice 187 1 (by decide) ++
    (termSlice 188 1 (by decide) ++
    (termSlice 189 1 (by decide) ++
    (termSlice 190 1 (by decide) ++
    (termSlice 191 1 (by decide) ++
    (termSlice 192 1 (by decide) ++
    (termSlice 193 1 (by decide) ++
    (termSlice 194 1 (by decide) ++
    (termSlice 195 1 (by decide) ++
    (termSlice 196 1 (by decide) ++
    (termSlice 197 1 (by decide) ++
    (termSlice 198 1 (by decide) ++
    (termSlice 199 1 (by decide) ++
    (termSlice 200 1 (by decide) ++
    (termSlice 201 1 (by decide) ++
    (termSlice 202 1 (by decide) ++
    (termSlice 203 1 (by decide) ++
    (termSlice 204 1 (by decide) ++
    (termSlice 205 1 (by decide) ++
    (termSlice 206 1 (by decide) ++
    (termSlice 207 1 (by decide) ++
    (termSlice 208 1 (by decide) ++
    (termSlice 209 1 (by decide) ++
    (termSlice 210 1 (by decide) ++
    (termSlice 211 1 (by decide) ++
    (termSlice 212 1 (by decide) ++
    (termSlice 213 1 (by decide) ++
    (termSlice 214 1 (by decide) ++
    (termSlice 215 1 (by decide) ++
    (termSlice 216 1 (by decide) ++
    (termSlice 217 1 (by decide) ++
    (termSlice 218 1 (by decide) ++
    (termSlice 219 1 (by decide) ++
    (termSlice 220 1 (by decide) ++
    (termSlice 221 1 (by decide) ++
    (termSlice 222 1 (by decide) ++
    (termSlice 223 1 (by decide) ++
    (termSlice 224 1 (by decide) ++
    (termSlice 225 1 (by decide) ++
    (termSlice 226 1 (by decide) ++
    (termSlice 227 1 (by decide) ++
    (termSlice 228 1 (by decide) ++
    (termSlice 229 1 (by decide) ++
    (termSlice 230 1 (by decide) ++
    (termSlice 231 1 (by decide) ++
    (termSlice 232 1 (by decide) ++
    (termSlice 233 1 (by decide) ++
    (termSlice 234 1 (by decide) ++
    (termSlice 235 1 (by decide) ++
    (termSlice 236 1 (by decide) ++
    (termSlice 237 1 (by decide) ++
    (termSlice 238 1 (by decide) ++
    (termSlice 239 1 (by decide) ++
    (termSlice 240 1 (by decide) ++
    (termSlice 241 1 (by decide) ++
    (termSlice 242 1 (by decide) ++
    (termSlice 243 1 (by decide) ++
    (termSlice 244 1 (by decide) ++
    (termSlice 245 1 (by decide) ++
    (termSlice 246 1 (by decide) ++
    (termSlice 247 1 (by decide) ++
    (termSlice 248 1 (by decide) ++
    (termSlice 249 1 (by decide) ++
    (termSlice 250 1 (by decide) ++
    (termSlice 251 1 (by decide) ++
    (termSlice 252 1 (by decide) ++
    (termSlice 253 1 (by decide) ++
    (termSlice 254 1 (by decide) ++
    (termSlice 255 1 (by decide) ++
    (termSlice 256 1 (by decide) ++
    (termSlice 257 1 (by decide) ++
    (termSlice 258 1 (by decide) ++
    (termSlice 259 1 (by decide) ++
    (termSlice 260 1 (by decide) ++
    (termSlice 261 1 (by decide) ++
    (termSlice 262 1 (by decide) ++
    (termSlice 263 1 (by decide) ++
    (termSlice 264 1 (by decide) ++
    (termSlice 265 1 (by decide) ++
    (termSlice 266 1 (by decide) ++
    (termSlice 267 1 (by decide) ++
    (termSlice 268 1 (by decide) ++
    (termSlice 269 1 (by decide) ++
    (termSlice 270 1 (by decide) ++
    (termSlice 271 1 (by decide) ++
    (termSlice 272 1 (by decide) ++
    (termSlice 273 1 (by decide) ++
    (termSlice 274 1 (by decide) ++
    (termSlice 275 1 (by decide) ++
    (termSlice 276 1 (by decide) ++
    (termSlice 277 1 (by decide) ++
    (termSlice 278 1 (by decide) ++
    (termSlice 279 1 (by decide) ++
    (termSlice 280 1 (by decide) ++
    (termSlice 281 1 (by decide) ++
    (termSlice 282 1 (by decide) ++
    (termSlice 283 1 (by decide) ++
    (termSlice 284 1 (by decide) ++
    (termSlice 285 1 (by decide) ++
    (termSlice 286 1 (by decide) ++
    (termSlice 287 1 (by decide) ++
    (termSlice 288 1 (by decide) ++
    (termSlice 289 1 (by decide) ++
    (termSlice 290 1 (by decide) ++
    (termSlice 291 1 (by decide) ++
    (termSlice 292 1 (by decide) ++
    (termSlice 293 1 (by decide) ++
    (termSlice 294 1 (by decide) ++
    (termSlice 295 1 (by decide) ++
    (termSlice 296 1 (by decide) ++
    (termSlice 297 1 (by decide) ++
    (termSlice 298 1 (by decide) ++
    (termSlice 299 1 (by decide) ++
    (termSlice 300 1 (by decide) ++
    (termSlice 301 1 (by decide) ++
    (termSlice 302 1 (by decide) ++
    (termSlice 303 1 (by decide) ++
    (termSlice 304 1 (by decide) ++
    (termSlice 305 1 (by decide) ++
    (termSlice 306 1 (by decide) ++
    (termSlice 307 1 (by decide) ++
    (termSlice 308 1 (by decide) ++
    (termSlice 309 1 (by decide) ++
    (termSlice 310 1 (by decide) ++
    (termSlice 311 1 (by decide) ++
    (termSlice 312 1 (by decide) ++
    (termSlice 313 1 (by decide) ++
    (termSlice 314 1 (by decide) ++
    (termSlice 315 1 (by decide) ++
    (termSlice 316 1 (by decide) ++
    (termSlice 317 1 (by decide) ++
    (termSlice 318 1 (by decide) ++
    (termSlice 319 1 (by decide) ++
    (termSlice 320 1 (by decide) ++
    (termSlice 321 1 (by decide) ++
    (termSlice 322 1 (by decide) ++
    (termSlice 323 1 (by decide) ++
    (termSlice 324 1 (by decide) ++
    (termSlice 325 1 (by decide) ++
    (termSlice 326 1 (by decide) ++
    (termSlice 327 1 (by decide) ++
    (termSlice 328 1 (by decide) ++
    (termSlice 329 1 (by decide) ++
    (termSlice 330 1 (by decide) ++
    (termSlice 331 1 (by decide) ++
    (termSlice 332 1 (by decide) ++
    (termSlice 333 1 (by decide) ++
    (termSlice 334 1 (by decide) ++
    (termSlice 335 1 (by decide) ++
    (termSlice 336 1 (by decide) ++
    (termSlice 337 1 (by decide) ++
    (termSlice 338 1 (by decide)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
      ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
      )))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) := by
  rw [termSlice_append 112 1 226 (by decide),
    termSlice_append 113 1 225 (by decide),
    termSlice_append 114 1 224 (by decide),
    termSlice_append 115 1 223 (by decide),
    termSlice_append 116 1 222 (by decide),
    termSlice_append 117 1 221 (by decide),
    termSlice_append 118 1 220 (by decide),
    termSlice_append 119 1 219 (by decide),
    termSlice_append 120 1 218 (by decide),
    termSlice_append 121 1 217 (by decide),
    termSlice_append 122 1 216 (by decide),
    termSlice_append 123 1 215 (by decide),
    termSlice_append 124 1 214 (by decide),
    termSlice_append 125 1 213 (by decide),
    termSlice_append 126 1 212 (by decide),
    termSlice_append 127 1 211 (by decide),
    termSlice_append 128 1 210 (by decide),
    termSlice_append 129 1 209 (by decide),
    termSlice_append 130 1 208 (by decide),
    termSlice_append 131 1 207 (by decide),
    termSlice_append 132 1 206 (by decide),
    termSlice_append 133 1 205 (by decide),
    termSlice_append 134 1 204 (by decide),
    termSlice_append 135 1 203 (by decide),
    termSlice_append 136 1 202 (by decide),
    termSlice_append 137 1 201 (by decide),
    termSlice_append 138 1 200 (by decide),
    termSlice_append 139 1 199 (by decide),
    termSlice_append 140 1 198 (by decide),
    termSlice_append 141 1 197 (by decide),
    termSlice_append 142 1 196 (by decide),
    termSlice_append 143 1 195 (by decide),
    termSlice_append 144 1 194 (by decide),
    termSlice_append 145 1 193 (by decide),
    termSlice_append 146 1 192 (by decide),
    termSlice_append 147 1 191 (by decide),
    termSlice_append 148 1 190 (by decide),
    termSlice_append 149 1 189 (by decide),
    termSlice_append 150 1 188 (by decide),
    termSlice_append 151 1 187 (by decide),
    termSlice_append 152 1 186 (by decide),
    termSlice_append 153 1 185 (by decide),
    termSlice_append 154 1 184 (by decide),
    termSlice_append 155 1 183 (by decide),
    termSlice_append 156 1 182 (by decide),
    termSlice_append 157 1 181 (by decide),
    termSlice_append 158 1 180 (by decide),
    termSlice_append 159 1 179 (by decide),
    termSlice_append 160 1 178 (by decide),
    termSlice_append 161 1 177 (by decide),
    termSlice_append 162 1 176 (by decide),
    termSlice_append 163 1 175 (by decide),
    termSlice_append 164 1 174 (by decide),
    termSlice_append 165 1 173 (by decide),
    termSlice_append 166 1 172 (by decide),
    termSlice_append 167 1 171 (by decide),
    partitionFrom168]

private theorem partitionFrom056 :
    termSlice 56 283 (by decide) =
    termSlice 56 1 (by decide) ++
    (termSlice 57 1 (by decide) ++
    (termSlice 58 1 (by decide) ++
    (termSlice 59 1 (by decide) ++
    (termSlice 60 1 (by decide) ++
    (termSlice 61 1 (by decide) ++
    (termSlice 62 1 (by decide) ++
    (termSlice 63 1 (by decide) ++
    (termSlice 64 1 (by decide) ++
    (termSlice 65 1 (by decide) ++
    (termSlice 66 1 (by decide) ++
    (termSlice 67 1 (by decide) ++
    (termSlice 68 1 (by decide) ++
    (termSlice 69 1 (by decide) ++
    (termSlice 70 1 (by decide) ++
    (termSlice 71 1 (by decide) ++
    (termSlice 72 1 (by decide) ++
    (termSlice 73 1 (by decide) ++
    (termSlice 74 1 (by decide) ++
    (termSlice 75 1 (by decide) ++
    (termSlice 76 1 (by decide) ++
    (termSlice 77 1 (by decide) ++
    (termSlice 78 1 (by decide) ++
    (termSlice 79 1 (by decide) ++
    (termSlice 80 1 (by decide) ++
    (termSlice 81 1 (by decide) ++
    (termSlice 82 1 (by decide) ++
    (termSlice 83 1 (by decide) ++
    (termSlice 84 1 (by decide) ++
    (termSlice 85 1 (by decide) ++
    (termSlice 86 1 (by decide) ++
    (termSlice 87 1 (by decide) ++
    (termSlice 88 1 (by decide) ++
    (termSlice 89 1 (by decide) ++
    (termSlice 90 1 (by decide) ++
    (termSlice 91 1 (by decide) ++
    (termSlice 92 1 (by decide) ++
    (termSlice 93 1 (by decide) ++
    (termSlice 94 1 (by decide) ++
    (termSlice 95 1 (by decide) ++
    (termSlice 96 1 (by decide) ++
    (termSlice 97 1 (by decide) ++
    (termSlice 98 1 (by decide) ++
    (termSlice 99 1 (by decide) ++
    (termSlice 100 1 (by decide) ++
    (termSlice 101 1 (by decide) ++
    (termSlice 102 1 (by decide) ++
    (termSlice 103 1 (by decide) ++
    (termSlice 104 1 (by decide) ++
    (termSlice 105 1 (by decide) ++
    (termSlice 106 1 (by decide) ++
    (termSlice 107 1 (by decide) ++
    (termSlice 108 1 (by decide) ++
    (termSlice 109 1 (by decide) ++
    (termSlice 110 1 (by decide) ++
    (termSlice 111 1 (by decide) ++
    (termSlice 112 1 (by decide) ++
    (termSlice 113 1 (by decide) ++
    (termSlice 114 1 (by decide) ++
    (termSlice 115 1 (by decide) ++
    (termSlice 116 1 (by decide) ++
    (termSlice 117 1 (by decide) ++
    (termSlice 118 1 (by decide) ++
    (termSlice 119 1 (by decide) ++
    (termSlice 120 1 (by decide) ++
    (termSlice 121 1 (by decide) ++
    (termSlice 122 1 (by decide) ++
    (termSlice 123 1 (by decide) ++
    (termSlice 124 1 (by decide) ++
    (termSlice 125 1 (by decide) ++
    (termSlice 126 1 (by decide) ++
    (termSlice 127 1 (by decide) ++
    (termSlice 128 1 (by decide) ++
    (termSlice 129 1 (by decide) ++
    (termSlice 130 1 (by decide) ++
    (termSlice 131 1 (by decide) ++
    (termSlice 132 1 (by decide) ++
    (termSlice 133 1 (by decide) ++
    (termSlice 134 1 (by decide) ++
    (termSlice 135 1 (by decide) ++
    (termSlice 136 1 (by decide) ++
    (termSlice 137 1 (by decide) ++
    (termSlice 138 1 (by decide) ++
    (termSlice 139 1 (by decide) ++
    (termSlice 140 1 (by decide) ++
    (termSlice 141 1 (by decide) ++
    (termSlice 142 1 (by decide) ++
    (termSlice 143 1 (by decide) ++
    (termSlice 144 1 (by decide) ++
    (termSlice 145 1 (by decide) ++
    (termSlice 146 1 (by decide) ++
    (termSlice 147 1 (by decide) ++
    (termSlice 148 1 (by decide) ++
    (termSlice 149 1 (by decide) ++
    (termSlice 150 1 (by decide) ++
    (termSlice 151 1 (by decide) ++
    (termSlice 152 1 (by decide) ++
    (termSlice 153 1 (by decide) ++
    (termSlice 154 1 (by decide) ++
    (termSlice 155 1 (by decide) ++
    (termSlice 156 1 (by decide) ++
    (termSlice 157 1 (by decide) ++
    (termSlice 158 1 (by decide) ++
    (termSlice 159 1 (by decide) ++
    (termSlice 160 1 (by decide) ++
    (termSlice 161 1 (by decide) ++
    (termSlice 162 1 (by decide) ++
    (termSlice 163 1 (by decide) ++
    (termSlice 164 1 (by decide) ++
    (termSlice 165 1 (by decide) ++
    (termSlice 166 1 (by decide) ++
    (termSlice 167 1 (by decide) ++
    (termSlice 168 1 (by decide) ++
    (termSlice 169 1 (by decide) ++
    (termSlice 170 1 (by decide) ++
    (termSlice 171 1 (by decide) ++
    (termSlice 172 1 (by decide) ++
    (termSlice 173 1 (by decide) ++
    (termSlice 174 1 (by decide) ++
    (termSlice 175 1 (by decide) ++
    (termSlice 176 1 (by decide) ++
    (termSlice 177 1 (by decide) ++
    (termSlice 178 1 (by decide) ++
    (termSlice 179 1 (by decide) ++
    (termSlice 180 1 (by decide) ++
    (termSlice 181 1 (by decide) ++
    (termSlice 182 1 (by decide) ++
    (termSlice 183 1 (by decide) ++
    (termSlice 184 1 (by decide) ++
    (termSlice 185 1 (by decide) ++
    (termSlice 186 1 (by decide) ++
    (termSlice 187 1 (by decide) ++
    (termSlice 188 1 (by decide) ++
    (termSlice 189 1 (by decide) ++
    (termSlice 190 1 (by decide) ++
    (termSlice 191 1 (by decide) ++
    (termSlice 192 1 (by decide) ++
    (termSlice 193 1 (by decide) ++
    (termSlice 194 1 (by decide) ++
    (termSlice 195 1 (by decide) ++
    (termSlice 196 1 (by decide) ++
    (termSlice 197 1 (by decide) ++
    (termSlice 198 1 (by decide) ++
    (termSlice 199 1 (by decide) ++
    (termSlice 200 1 (by decide) ++
    (termSlice 201 1 (by decide) ++
    (termSlice 202 1 (by decide) ++
    (termSlice 203 1 (by decide) ++
    (termSlice 204 1 (by decide) ++
    (termSlice 205 1 (by decide) ++
    (termSlice 206 1 (by decide) ++
    (termSlice 207 1 (by decide) ++
    (termSlice 208 1 (by decide) ++
    (termSlice 209 1 (by decide) ++
    (termSlice 210 1 (by decide) ++
    (termSlice 211 1 (by decide) ++
    (termSlice 212 1 (by decide) ++
    (termSlice 213 1 (by decide) ++
    (termSlice 214 1 (by decide) ++
    (termSlice 215 1 (by decide) ++
    (termSlice 216 1 (by decide) ++
    (termSlice 217 1 (by decide) ++
    (termSlice 218 1 (by decide) ++
    (termSlice 219 1 (by decide) ++
    (termSlice 220 1 (by decide) ++
    (termSlice 221 1 (by decide) ++
    (termSlice 222 1 (by decide) ++
    (termSlice 223 1 (by decide) ++
    (termSlice 224 1 (by decide) ++
    (termSlice 225 1 (by decide) ++
    (termSlice 226 1 (by decide) ++
    (termSlice 227 1 (by decide) ++
    (termSlice 228 1 (by decide) ++
    (termSlice 229 1 (by decide) ++
    (termSlice 230 1 (by decide) ++
    (termSlice 231 1 (by decide) ++
    (termSlice 232 1 (by decide) ++
    (termSlice 233 1 (by decide) ++
    (termSlice 234 1 (by decide) ++
    (termSlice 235 1 (by decide) ++
    (termSlice 236 1 (by decide) ++
    (termSlice 237 1 (by decide) ++
    (termSlice 238 1 (by decide) ++
    (termSlice 239 1 (by decide) ++
    (termSlice 240 1 (by decide) ++
    (termSlice 241 1 (by decide) ++
    (termSlice 242 1 (by decide) ++
    (termSlice 243 1 (by decide) ++
    (termSlice 244 1 (by decide) ++
    (termSlice 245 1 (by decide) ++
    (termSlice 246 1 (by decide) ++
    (termSlice 247 1 (by decide) ++
    (termSlice 248 1 (by decide) ++
    (termSlice 249 1 (by decide) ++
    (termSlice 250 1 (by decide) ++
    (termSlice 251 1 (by decide) ++
    (termSlice 252 1 (by decide) ++
    (termSlice 253 1 (by decide) ++
    (termSlice 254 1 (by decide) ++
    (termSlice 255 1 (by decide) ++
    (termSlice 256 1 (by decide) ++
    (termSlice 257 1 (by decide) ++
    (termSlice 258 1 (by decide) ++
    (termSlice 259 1 (by decide) ++
    (termSlice 260 1 (by decide) ++
    (termSlice 261 1 (by decide) ++
    (termSlice 262 1 (by decide) ++
    (termSlice 263 1 (by decide) ++
    (termSlice 264 1 (by decide) ++
    (termSlice 265 1 (by decide) ++
    (termSlice 266 1 (by decide) ++
    (termSlice 267 1 (by decide) ++
    (termSlice 268 1 (by decide) ++
    (termSlice 269 1 (by decide) ++
    (termSlice 270 1 (by decide) ++
    (termSlice 271 1 (by decide) ++
    (termSlice 272 1 (by decide) ++
    (termSlice 273 1 (by decide) ++
    (termSlice 274 1 (by decide) ++
    (termSlice 275 1 (by decide) ++
    (termSlice 276 1 (by decide) ++
    (termSlice 277 1 (by decide) ++
    (termSlice 278 1 (by decide) ++
    (termSlice 279 1 (by decide) ++
    (termSlice 280 1 (by decide) ++
    (termSlice 281 1 (by decide) ++
    (termSlice 282 1 (by decide) ++
    (termSlice 283 1 (by decide) ++
    (termSlice 284 1 (by decide) ++
    (termSlice 285 1 (by decide) ++
    (termSlice 286 1 (by decide) ++
    (termSlice 287 1 (by decide) ++
    (termSlice 288 1 (by decide) ++
    (termSlice 289 1 (by decide) ++
    (termSlice 290 1 (by decide) ++
    (termSlice 291 1 (by decide) ++
    (termSlice 292 1 (by decide) ++
    (termSlice 293 1 (by decide) ++
    (termSlice 294 1 (by decide) ++
    (termSlice 295 1 (by decide) ++
    (termSlice 296 1 (by decide) ++
    (termSlice 297 1 (by decide) ++
    (termSlice 298 1 (by decide) ++
    (termSlice 299 1 (by decide) ++
    (termSlice 300 1 (by decide) ++
    (termSlice 301 1 (by decide) ++
    (termSlice 302 1 (by decide) ++
    (termSlice 303 1 (by decide) ++
    (termSlice 304 1 (by decide) ++
    (termSlice 305 1 (by decide) ++
    (termSlice 306 1 (by decide) ++
    (termSlice 307 1 (by decide) ++
    (termSlice 308 1 (by decide) ++
    (termSlice 309 1 (by decide) ++
    (termSlice 310 1 (by decide) ++
    (termSlice 311 1 (by decide) ++
    (termSlice 312 1 (by decide) ++
    (termSlice 313 1 (by decide) ++
    (termSlice 314 1 (by decide) ++
    (termSlice 315 1 (by decide) ++
    (termSlice 316 1 (by decide) ++
    (termSlice 317 1 (by decide) ++
    (termSlice 318 1 (by decide) ++
    (termSlice 319 1 (by decide) ++
    (termSlice 320 1 (by decide) ++
    (termSlice 321 1 (by decide) ++
    (termSlice 322 1 (by decide) ++
    (termSlice 323 1 (by decide) ++
    (termSlice 324 1 (by decide) ++
    (termSlice 325 1 (by decide) ++
    (termSlice 326 1 (by decide) ++
    (termSlice 327 1 (by decide) ++
    (termSlice 328 1 (by decide) ++
    (termSlice 329 1 (by decide) ++
    (termSlice 330 1 (by decide) ++
    (termSlice 331 1 (by decide) ++
    (termSlice 332 1 (by decide) ++
    (termSlice 333 1 (by decide) ++
    (termSlice 334 1 (by decide) ++
    (termSlice 335 1 (by decide) ++
    (termSlice 336 1 (by decide) ++
    (termSlice 337 1 (by decide) ++
    (termSlice 338 1 (by decide)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
      ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
      ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
      )))))))))))))))))))))))))))))))))))))))))))))) := by
  rw [termSlice_append 56 1 282 (by decide),
    termSlice_append 57 1 281 (by decide),
    termSlice_append 58 1 280 (by decide),
    termSlice_append 59 1 279 (by decide),
    termSlice_append 60 1 278 (by decide),
    termSlice_append 61 1 277 (by decide),
    termSlice_append 62 1 276 (by decide),
    termSlice_append 63 1 275 (by decide),
    termSlice_append 64 1 274 (by decide),
    termSlice_append 65 1 273 (by decide),
    termSlice_append 66 1 272 (by decide),
    termSlice_append 67 1 271 (by decide),
    termSlice_append 68 1 270 (by decide),
    termSlice_append 69 1 269 (by decide),
    termSlice_append 70 1 268 (by decide),
    termSlice_append 71 1 267 (by decide),
    termSlice_append 72 1 266 (by decide),
    termSlice_append 73 1 265 (by decide),
    termSlice_append 74 1 264 (by decide),
    termSlice_append 75 1 263 (by decide),
    termSlice_append 76 1 262 (by decide),
    termSlice_append 77 1 261 (by decide),
    termSlice_append 78 1 260 (by decide),
    termSlice_append 79 1 259 (by decide),
    termSlice_append 80 1 258 (by decide),
    termSlice_append 81 1 257 (by decide),
    termSlice_append 82 1 256 (by decide),
    termSlice_append 83 1 255 (by decide),
    termSlice_append 84 1 254 (by decide),
    termSlice_append 85 1 253 (by decide),
    termSlice_append 86 1 252 (by decide),
    termSlice_append 87 1 251 (by decide),
    termSlice_append 88 1 250 (by decide),
    termSlice_append 89 1 249 (by decide),
    termSlice_append 90 1 248 (by decide),
    termSlice_append 91 1 247 (by decide),
    termSlice_append 92 1 246 (by decide),
    termSlice_append 93 1 245 (by decide),
    termSlice_append 94 1 244 (by decide),
    termSlice_append 95 1 243 (by decide),
    termSlice_append 96 1 242 (by decide),
    termSlice_append 97 1 241 (by decide),
    termSlice_append 98 1 240 (by decide),
    termSlice_append 99 1 239 (by decide),
    termSlice_append 100 1 238 (by decide),
    termSlice_append 101 1 237 (by decide),
    termSlice_append 102 1 236 (by decide),
    termSlice_append 103 1 235 (by decide),
    termSlice_append 104 1 234 (by decide),
    termSlice_append 105 1 233 (by decide),
    termSlice_append 106 1 232 (by decide),
    termSlice_append 107 1 231 (by decide),
    termSlice_append 108 1 230 (by decide),
    termSlice_append 109 1 229 (by decide),
    termSlice_append 110 1 228 (by decide),
    termSlice_append 111 1 227 (by decide),
    partitionFrom112]

theorem partition : EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.terms =
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 0 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 1 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 2 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 3 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 4 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 5 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 6 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 7 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 8 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 9 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 10 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 11 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 12 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 13 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 14 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 15 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 16 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 17 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 18 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 19 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 20 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 21 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 22 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 23 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 24 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 25 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 26 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 27 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 28 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 29 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 30 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 31 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 32 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 33 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 34 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 35 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 36 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 37 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 38 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 39 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 40 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 41 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 42 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 43 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 44 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 45 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 46 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 47 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 48 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 49 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 50 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 51 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 52 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 53 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 54 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 55 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 56 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 57 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 58 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 59 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 60 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 61 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 62 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 63 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 64 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 65 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 66 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 67 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 68 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 69 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 70 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 71 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 72 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 73 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 74 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 75 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 76 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 77 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 78 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 79 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 80 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 81 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 82 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 83 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 84 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 85 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 86 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 87 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 88 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 89 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 90 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 91 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 92 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 93 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 94 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 95 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 96 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 97 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 98 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 99 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 100 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 101 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 102 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 103 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 104 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 105 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 106 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 107 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 108 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 109 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 110 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 111 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 112 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 113 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 114 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 115 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 116 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 117 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 118 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 119 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 120 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 121 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 122 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 123 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 124 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 125 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 126 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 127 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 128 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 129 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 130 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 131 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 132 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 133 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 134 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 135 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 136 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 137 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 138 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 139 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 140 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 141 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 142 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 143 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 144 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 145 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 146 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 147 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 148 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 149 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 150 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 151 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 152 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 153 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 154 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 155 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 156 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 157 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 158 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 159 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 160 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 161 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 162 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 163 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 164 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 165 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 166 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 167 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 168 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 169 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 170 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 171 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 172 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 173 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 174 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 175 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 176 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 177 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 178 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 179 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 180 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 181 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 182 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 183 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 184 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 185 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 186 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 187 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 188 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 189 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 190 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 191 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 192 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 193 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 194 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 195 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 196 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 197 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 198 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 199 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 200 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 201 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 202 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 203 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 204 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 205 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 206 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 207 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 208 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 209 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 210 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 211 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 212 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 213 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 214 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 215 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 216 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 217 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 218 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 219 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 220 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 221 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 222 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 223 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 224 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 225 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 226 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 227 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 228 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 229 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 230 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 231 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 232 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 233 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 234 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 235 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 236 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 237 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 238 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 239 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 240 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 241 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 242 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 243 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 244 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 245 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 246 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 247 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 248 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 249 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 250 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 251 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 252 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 253 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 254 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 255 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 256 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 257 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 258 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 259 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 260 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 261 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 262 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 263 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 264 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 265 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 266 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 267 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 268 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 269 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 270 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 271 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 272 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 273 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 274 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 275 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 276 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 277 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 278 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 279 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 280 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 281 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 282 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 283 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 284 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 285 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 286 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 287 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 288 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 289 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 290 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 291 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 292 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 293 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 294 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 295 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 296 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 297 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 298 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 299 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 300 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 301 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 302 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 303 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 304 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 305 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 306 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 307 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 308 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 309 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 310 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 311 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 312 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 313 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 314 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 315 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 316 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 317 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 318 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 319 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 320 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 321 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 322 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 323 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 324 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 325 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 326 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 327 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 328 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 329 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 330 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 331 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 332 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 333 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 334 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 335 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 336 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 337 1 (by decide) ++
    (EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.termSlice 338 1 (by
      decide))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
        ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
        ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
        ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
        ))))))))))))))) := by
  rw [← termSlice_full]
  rw [termSlice_append 0 1 338 (by decide),
    termSlice_append 1 1 337 (by decide),
    termSlice_append 2 1 336 (by decide),
    termSlice_append 3 1 335 (by decide),
    termSlice_append 4 1 334 (by decide),
    termSlice_append 5 1 333 (by decide),
    termSlice_append 6 1 332 (by decide),
    termSlice_append 7 1 331 (by decide),
    termSlice_append 8 1 330 (by decide),
    termSlice_append 9 1 329 (by decide),
    termSlice_append 10 1 328 (by decide),
    termSlice_append 11 1 327 (by decide),
    termSlice_append 12 1 326 (by decide),
    termSlice_append 13 1 325 (by decide),
    termSlice_append 14 1 324 (by decide),
    termSlice_append 15 1 323 (by decide),
    termSlice_append 16 1 322 (by decide),
    termSlice_append 17 1 321 (by decide),
    termSlice_append 18 1 320 (by decide),
    termSlice_append 19 1 319 (by decide),
    termSlice_append 20 1 318 (by decide),
    termSlice_append 21 1 317 (by decide),
    termSlice_append 22 1 316 (by decide),
    termSlice_append 23 1 315 (by decide),
    termSlice_append 24 1 314 (by decide),
    termSlice_append 25 1 313 (by decide),
    termSlice_append 26 1 312 (by decide),
    termSlice_append 27 1 311 (by decide),
    termSlice_append 28 1 310 (by decide),
    termSlice_append 29 1 309 (by decide),
    termSlice_append 30 1 308 (by decide),
    termSlice_append 31 1 307 (by decide),
    termSlice_append 32 1 306 (by decide),
    termSlice_append 33 1 305 (by decide),
    termSlice_append 34 1 304 (by decide),
    termSlice_append 35 1 303 (by decide),
    termSlice_append 36 1 302 (by decide),
    termSlice_append 37 1 301 (by decide),
    termSlice_append 38 1 300 (by decide),
    termSlice_append 39 1 299 (by decide),
    termSlice_append 40 1 298 (by decide),
    termSlice_append 41 1 297 (by decide),
    termSlice_append 42 1 296 (by decide),
    termSlice_append 43 1 295 (by decide),
    termSlice_append 44 1 294 (by decide),
    termSlice_append 45 1 293 (by decide),
    termSlice_append 46 1 292 (by decide),
    termSlice_append 47 1 291 (by decide),
    termSlice_append 48 1 290 (by decide),
    termSlice_append 49 1 289 (by decide),
    termSlice_append 50 1 288 (by decide),
    termSlice_append 51 1 287 (by decide),
    termSlice_append 52 1 286 (by decide),
    termSlice_append 53 1 285 (by decide),
    termSlice_append 54 1 284 (by decide),
    termSlice_append 55 1 283 (by decide),
    partitionFrom056]

private theorem sourceBlock345UpperMerge03Part0000 :
    termSlice 0 16 (by decide) = Block345UpperMerge03Part0000.source := by
  rw [termSlice_append 0 1 15 (by decide),
    termSlice_append 1 1 14 (by decide),
    termSlice_append 2 1 13 (by decide),
    termSlice_append 3 1 12 (by decide),
    termSlice_append 4 1 11 (by decide),
    termSlice_append 5 1 10 (by decide),
    termSlice_append 6 1 9 (by decide),
    termSlice_append 7 1 8 (by decide),
    termSlice_append 8 1 7 (by decide),
    termSlice_append 9 1 6 (by decide),
    termSlice_append 10 1 5 (by decide),
    termSlice_append 11 1 4 (by decide),
    termSlice_append 12 1 3 (by decide),
    termSlice_append 13 1 2 (by decide),
    termSlice_append 14 1 1 (by decide)]
  simp only [List.append_assoc,
    Block345UpperMerge03Part0000.source,
    Block345UpperMerge02Part0000.source,
    Block345UpperMerge01Part0000.source,
    Block345UpperMerge00Part0000.source,
    BlockSource345UpperRows000Count001.source,
    BlockSource345UpperRows001Count001.source,
    Block345UpperMerge00Part0001.source,
    BlockSource345UpperRows002Count001.source,
    BlockSource345UpperRows003Count001.source,
    Block345UpperMerge01Part0001.source,
    Block345UpperMerge00Part0002.source,
    BlockSource345UpperRows004Count001.source,
    BlockSource345UpperRows005Count001.source,
    Block345UpperMerge00Part0003.source,
    BlockSource345UpperRows006Count001.source,
    BlockSource345UpperRows007Count001.source,
    Block345UpperMerge02Part0001.source,
    Block345UpperMerge01Part0002.source,
    Block345UpperMerge00Part0004.source,
    BlockSource345UpperRows008Count001.source,
    BlockSource345UpperRows009Count001.source,
    Block345UpperMerge00Part0005.source,
    BlockSource345UpperRows010Count001.source,
    BlockSource345UpperRows011Count001.source,
    Block345UpperMerge01Part0003.source,
    Block345UpperMerge00Part0006.source,
    BlockSource345UpperRows012Count001.source,
    BlockSource345UpperRows013Count001.source,
    Block345UpperMerge00Part0007.source,
    BlockSource345UpperRows014Count001.source,
    BlockSource345UpperRows015Count001.source]

private theorem sourceBlock345UpperMerge03Part0001 :
    termSlice 16 16 (by decide) = Block345UpperMerge03Part0001.source := by
  rw [termSlice_append 16 1 15 (by decide),
    termSlice_append 17 1 14 (by decide),
    termSlice_append 18 1 13 (by decide),
    termSlice_append 19 1 12 (by decide),
    termSlice_append 20 1 11 (by decide),
    termSlice_append 21 1 10 (by decide),
    termSlice_append 22 1 9 (by decide),
    termSlice_append 23 1 8 (by decide),
    termSlice_append 24 1 7 (by decide),
    termSlice_append 25 1 6 (by decide),
    termSlice_append 26 1 5 (by decide),
    termSlice_append 27 1 4 (by decide),
    termSlice_append 28 1 3 (by decide),
    termSlice_append 29 1 2 (by decide),
    termSlice_append 30 1 1 (by decide)]
  simp only [List.append_assoc,
    Block345UpperMerge03Part0001.source,
    Block345UpperMerge02Part0002.source,
    Block345UpperMerge01Part0004.source,
    Block345UpperMerge00Part0008.source,
    BlockSource345UpperRows016Count001.source,
    BlockSource345UpperRows017Count001.source,
    Block345UpperMerge00Part0009.source,
    BlockSource345UpperRows018Count001.source,
    BlockSource345UpperRows019Count001.source,
    Block345UpperMerge01Part0005.source,
    Block345UpperMerge00Part0010.source,
    BlockSource345UpperRows020Count001.source,
    BlockSource345UpperRows021Count001.source,
    Block345UpperMerge00Part0011.source,
    BlockSource345UpperRows022Count001.source,
    BlockSource345UpperRows023Count001.source,
    Block345UpperMerge02Part0003.source,
    Block345UpperMerge01Part0006.source,
    Block345UpperMerge00Part0012.source,
    BlockSource345UpperRows024Count001.source,
    BlockSource345UpperRows025Count001.source,
    Block345UpperMerge00Part0013.source,
    BlockSource345UpperRows026Count001.source,
    BlockSource345UpperRows027Count001.source,
    Block345UpperMerge01Part0007.source,
    Block345UpperMerge00Part0014.source,
    BlockSource345UpperRows028Count001.source,
    BlockSource345UpperRows029Count001.source,
    Block345UpperMerge00Part0015.source,
    BlockSource345UpperRows030Count001.source,
    BlockSource345UpperRows031Count001.source]

private theorem sourceBlock345UpperMerge04Part0000 :
    termSlice 0 32 (by decide) = Block345UpperMerge04Part0000.source := by
  rw [Block345UpperMerge04Part0000.source,
    termSlice_append 0 16 16 (by decide),
    sourceBlock345UpperMerge03Part0000, sourceBlock345UpperMerge03Part0001]

private theorem sourceBlock345UpperMerge03Part0002 :
    termSlice 32 16 (by decide) = Block345UpperMerge03Part0002.source := by
  rw [termSlice_append 32 1 15 (by decide),
    termSlice_append 33 1 14 (by decide),
    termSlice_append 34 1 13 (by decide),
    termSlice_append 35 1 12 (by decide),
    termSlice_append 36 1 11 (by decide),
    termSlice_append 37 1 10 (by decide),
    termSlice_append 38 1 9 (by decide),
    termSlice_append 39 1 8 (by decide),
    termSlice_append 40 1 7 (by decide),
    termSlice_append 41 1 6 (by decide),
    termSlice_append 42 1 5 (by decide),
    termSlice_append 43 1 4 (by decide),
    termSlice_append 44 1 3 (by decide),
    termSlice_append 45 1 2 (by decide),
    termSlice_append 46 1 1 (by decide)]
  simp only [List.append_assoc,
    Block345UpperMerge03Part0002.source,
    Block345UpperMerge02Part0004.source,
    Block345UpperMerge01Part0008.source,
    Block345UpperMerge00Part0016.source,
    BlockSource345UpperRows032Count001.source,
    BlockSource345UpperRows033Count001.source,
    Block345UpperMerge00Part0017.source,
    BlockSource345UpperRows034Count001.source,
    BlockSource345UpperRows035Count001.source,
    Block345UpperMerge01Part0009.source,
    Block345UpperMerge00Part0018.source,
    BlockSource345UpperRows036Count001.source,
    BlockSource345UpperRows037Count001.source,
    Block345UpperMerge00Part0019.source,
    BlockSource345UpperRows038Count001.source,
    BlockSource345UpperRows039Count001.source,
    Block345UpperMerge02Part0005.source,
    Block345UpperMerge01Part0010.source,
    Block345UpperMerge00Part0020.source,
    BlockSource345UpperRows040Count001.source,
    BlockSource345UpperRows041Count001.source,
    Block345UpperMerge00Part0021.source,
    BlockSource345UpperRows042Count001.source,
    BlockSource345UpperRows043Count001.source,
    Block345UpperMerge01Part0011.source,
    Block345UpperMerge00Part0022.source,
    BlockSource345UpperRows044Count001.source,
    BlockSource345UpperRows045Count001.source,
    Block345UpperMerge00Part0023.source,
    BlockSource345UpperRows046Count001.source,
    BlockSource345UpperRows047Count001.source]

private theorem sourceBlock345UpperMerge03Part0003 :
    termSlice 48 16 (by decide) = Block345UpperMerge03Part0003.source := by
  rw [termSlice_append 48 1 15 (by decide),
    termSlice_append 49 1 14 (by decide),
    termSlice_append 50 1 13 (by decide),
    termSlice_append 51 1 12 (by decide),
    termSlice_append 52 1 11 (by decide),
    termSlice_append 53 1 10 (by decide),
    termSlice_append 54 1 9 (by decide),
    termSlice_append 55 1 8 (by decide),
    termSlice_append 56 1 7 (by decide),
    termSlice_append 57 1 6 (by decide),
    termSlice_append 58 1 5 (by decide),
    termSlice_append 59 1 4 (by decide),
    termSlice_append 60 1 3 (by decide),
    termSlice_append 61 1 2 (by decide),
    termSlice_append 62 1 1 (by decide)]
  simp only [List.append_assoc,
    Block345UpperMerge03Part0003.source,
    Block345UpperMerge02Part0006.source,
    Block345UpperMerge01Part0012.source,
    Block345UpperMerge00Part0024.source,
    BlockSource345UpperRows048Count001.source,
    BlockSource345UpperRows049Count001.source,
    Block345UpperMerge00Part0025.source,
    BlockSource345UpperRows050Count001.source,
    BlockSource345UpperRows051Count001.source,
    Block345UpperMerge01Part0013.source,
    Block345UpperMerge00Part0026.source,
    BlockSource345UpperRows052Count001.source,
    BlockSource345UpperRows053Count001.source,
    Block345UpperMerge00Part0027.source,
    BlockSource345UpperRows054Count001.source,
    BlockSource345UpperRows055Count001.source,
    Block345UpperMerge02Part0007.source,
    Block345UpperMerge01Part0014.source,
    Block345UpperMerge00Part0028.source,
    BlockSource345UpperRows056Count001.source,
    BlockSource345UpperRows057Count001.source,
    Block345UpperMerge00Part0029.source,
    BlockSource345UpperRows058Count001.source,
    BlockSource345UpperRows059Count001.source,
    Block345UpperMerge01Part0015.source,
    Block345UpperMerge00Part0030.source,
    BlockSource345UpperRows060Count001.source,
    BlockSource345UpperRows061Count001.source,
    Block345UpperMerge00Part0031.source,
    BlockSource345UpperRows062Count001.source,
    BlockSource345UpperRows063Count001.source]

private theorem sourceBlock345UpperMerge04Part0001 :
    termSlice 32 32 (by decide) = Block345UpperMerge04Part0001.source := by
  rw [Block345UpperMerge04Part0001.source,
    termSlice_append 32 16 16 (by decide),
    sourceBlock345UpperMerge03Part0002, sourceBlock345UpperMerge03Part0003]

private theorem sourceBlock345UpperMerge05Part0000 :
    termSlice 0 64 (by decide) = Block345UpperMerge05Part0000.source := by
  rw [Block345UpperMerge05Part0000.source,
    termSlice_append 0 32 32 (by decide),
    sourceBlock345UpperMerge04Part0000, sourceBlock345UpperMerge04Part0001]

private theorem sourceBlock345UpperMerge03Part0004 :
    termSlice 64 16 (by decide) = Block345UpperMerge03Part0004.source := by
  rw [termSlice_append 64 1 15 (by decide),
    termSlice_append 65 1 14 (by decide),
    termSlice_append 66 1 13 (by decide),
    termSlice_append 67 1 12 (by decide),
    termSlice_append 68 1 11 (by decide),
    termSlice_append 69 1 10 (by decide),
    termSlice_append 70 1 9 (by decide),
    termSlice_append 71 1 8 (by decide),
    termSlice_append 72 1 7 (by decide),
    termSlice_append 73 1 6 (by decide),
    termSlice_append 74 1 5 (by decide),
    termSlice_append 75 1 4 (by decide),
    termSlice_append 76 1 3 (by decide),
    termSlice_append 77 1 2 (by decide),
    termSlice_append 78 1 1 (by decide)]
  simp only [List.append_assoc,
    Block345UpperMerge03Part0004.source,
    Block345UpperMerge02Part0008.source,
    Block345UpperMerge01Part0016.source,
    Block345UpperMerge00Part0032.source,
    BlockSource345UpperRows064Count001.source,
    BlockSource345UpperRows065Count001.source,
    Block345UpperMerge00Part0033.source,
    BlockSource345UpperRows066Count001.source,
    BlockSource345UpperRows067Count001.source,
    Block345UpperMerge01Part0017.source,
    Block345UpperMerge00Part0034.source,
    BlockSource345UpperRows068Count001.source,
    BlockSource345UpperRows069Count001.source,
    Block345UpperMerge00Part0035.source,
    BlockSource345UpperRows070Count001.source,
    BlockSource345UpperRows071Count001.source,
    Block345UpperMerge02Part0009.source,
    Block345UpperMerge01Part0018.source,
    Block345UpperMerge00Part0036.source,
    BlockSource345UpperRows072Count001.source,
    BlockSource345UpperRows073Count001.source,
    Block345UpperMerge00Part0037.source,
    BlockSource345UpperRows074Count001.source,
    BlockSource345UpperRows075Count001.source,
    Block345UpperMerge01Part0019.source,
    Block345UpperMerge00Part0038.source,
    BlockSource345UpperRows076Count001.source,
    BlockSource345UpperRows077Count001.source,
    Block345UpperMerge00Part0039.source,
    BlockSource345UpperRows078Count001.source,
    BlockSource345UpperRows079Count001.source]

private theorem sourceBlock345UpperMerge03Part0005 :
    termSlice 80 16 (by decide) = Block345UpperMerge03Part0005.source := by
  rw [termSlice_append 80 1 15 (by decide),
    termSlice_append 81 1 14 (by decide),
    termSlice_append 82 1 13 (by decide),
    termSlice_append 83 1 12 (by decide),
    termSlice_append 84 1 11 (by decide),
    termSlice_append 85 1 10 (by decide),
    termSlice_append 86 1 9 (by decide),
    termSlice_append 87 1 8 (by decide),
    termSlice_append 88 1 7 (by decide),
    termSlice_append 89 1 6 (by decide),
    termSlice_append 90 1 5 (by decide),
    termSlice_append 91 1 4 (by decide),
    termSlice_append 92 1 3 (by decide),
    termSlice_append 93 1 2 (by decide),
    termSlice_append 94 1 1 (by decide)]
  simp only [List.append_assoc,
    Block345UpperMerge03Part0005.source,
    Block345UpperMerge02Part0010.source,
    Block345UpperMerge01Part0020.source,
    Block345UpperMerge00Part0040.source,
    BlockSource345UpperRows080Count001.source,
    BlockSource345UpperRows081Count001.source,
    Block345UpperMerge00Part0041.source,
    BlockSource345UpperRows082Count001.source,
    BlockSource345UpperRows083Count001.source,
    Block345UpperMerge01Part0021.source,
    Block345UpperMerge00Part0042.source,
    BlockSource345UpperRows084Count001.source,
    BlockSource345UpperRows085Count001.source,
    Block345UpperMerge00Part0043.source,
    BlockSource345UpperRows086Count001.source,
    BlockSource345UpperRows087Count001.source,
    Block345UpperMerge02Part0011.source,
    Block345UpperMerge01Part0022.source,
    Block345UpperMerge00Part0044.source,
    BlockSource345UpperRows088Count001.source,
    BlockSource345UpperRows089Count001.source,
    Block345UpperMerge00Part0045.source,
    BlockSource345UpperRows090Count001.source,
    BlockSource345UpperRows091Count001.source,
    Block345UpperMerge01Part0023.source,
    Block345UpperMerge00Part0046.source,
    BlockSource345UpperRows092Count001.source,
    BlockSource345UpperRows093Count001.source,
    Block345UpperMerge00Part0047.source,
    BlockSource345UpperRows094Count001.source,
    BlockSource345UpperRows095Count001.source]

private theorem sourceBlock345UpperMerge04Part0002 :
    termSlice 64 32 (by decide) = Block345UpperMerge04Part0002.source := by
  rw [Block345UpperMerge04Part0002.source,
    termSlice_append 64 16 16 (by decide),
    sourceBlock345UpperMerge03Part0004, sourceBlock345UpperMerge03Part0005]

private theorem sourceBlock345UpperMerge03Part0006 :
    termSlice 96 16 (by decide) = Block345UpperMerge03Part0006.source := by
  rw [termSlice_append 96 1 15 (by decide),
    termSlice_append 97 1 14 (by decide),
    termSlice_append 98 1 13 (by decide),
    termSlice_append 99 1 12 (by decide),
    termSlice_append 100 1 11 (by decide),
    termSlice_append 101 1 10 (by decide),
    termSlice_append 102 1 9 (by decide),
    termSlice_append 103 1 8 (by decide),
    termSlice_append 104 1 7 (by decide),
    termSlice_append 105 1 6 (by decide),
    termSlice_append 106 1 5 (by decide),
    termSlice_append 107 1 4 (by decide),
    termSlice_append 108 1 3 (by decide),
    termSlice_append 109 1 2 (by decide),
    termSlice_append 110 1 1 (by decide)]
  simp only [List.append_assoc,
    Block345UpperMerge03Part0006.source,
    Block345UpperMerge02Part0012.source,
    Block345UpperMerge01Part0024.source,
    Block345UpperMerge00Part0048.source,
    BlockSource345UpperRows096Count001.source,
    BlockSource345UpperRows097Count001.source,
    Block345UpperMerge00Part0049.source,
    BlockSource345UpperRows098Count001.source,
    BlockSource345UpperRows099Count001.source,
    Block345UpperMerge01Part0025.source,
    Block345UpperMerge00Part0050.source,
    BlockSource345UpperRows100Count001.source,
    BlockSource345UpperRows101Count001.source,
    Block345UpperMerge00Part0051.source,
    BlockSource345UpperRows102Count001.source,
    BlockSource345UpperRows103Count001.source,
    Block345UpperMerge02Part0013.source,
    Block345UpperMerge01Part0026.source,
    Block345UpperMerge00Part0052.source,
    BlockSource345UpperRows104Count001.source,
    BlockSource345UpperRows105Count001.source,
    Block345UpperMerge00Part0053.source,
    BlockSource345UpperRows106Count001.source,
    BlockSource345UpperRows107Count001.source,
    Block345UpperMerge01Part0027.source,
    Block345UpperMerge00Part0054.source,
    BlockSource345UpperRows108Count001.source,
    BlockSource345UpperRows109Count001.source,
    Block345UpperMerge00Part0055.source,
    BlockSource345UpperRows110Count001.source,
    BlockSource345UpperRows111Count001.source]

private theorem sourceBlock345UpperMerge03Part0007 :
    termSlice 112 16 (by decide) = Block345UpperMerge03Part0007.source := by
  rw [termSlice_append 112 1 15 (by decide),
    termSlice_append 113 1 14 (by decide),
    termSlice_append 114 1 13 (by decide),
    termSlice_append 115 1 12 (by decide),
    termSlice_append 116 1 11 (by decide),
    termSlice_append 117 1 10 (by decide),
    termSlice_append 118 1 9 (by decide),
    termSlice_append 119 1 8 (by decide),
    termSlice_append 120 1 7 (by decide),
    termSlice_append 121 1 6 (by decide),
    termSlice_append 122 1 5 (by decide),
    termSlice_append 123 1 4 (by decide),
    termSlice_append 124 1 3 (by decide),
    termSlice_append 125 1 2 (by decide),
    termSlice_append 126 1 1 (by decide)]
  simp only [List.append_assoc,
    Block345UpperMerge03Part0007.source,
    Block345UpperMerge02Part0014.source,
    Block345UpperMerge01Part0028.source,
    Block345UpperMerge00Part0056.source,
    BlockSource345UpperRows112Count001.source,
    BlockSource345UpperRows113Count001.source,
    Block345UpperMerge00Part0057.source,
    BlockSource345UpperRows114Count001.source,
    BlockSource345UpperRows115Count001.source,
    Block345UpperMerge01Part0029.source,
    Block345UpperMerge00Part0058.source,
    BlockSource345UpperRows116Count001.source,
    BlockSource345UpperRows117Count001.source,
    Block345UpperMerge00Part0059.source,
    BlockSource345UpperRows118Count001.source,
    BlockSource345UpperRows119Count001.source,
    Block345UpperMerge02Part0015.source,
    Block345UpperMerge01Part0030.source,
    Block345UpperMerge00Part0060.source,
    BlockSource345UpperRows120Count001.source,
    BlockSource345UpperRows121Count001.source,
    Block345UpperMerge00Part0061.source,
    BlockSource345UpperRows122Count001.source,
    BlockSource345UpperRows123Count001.source,
    Block345UpperMerge01Part0031.source,
    Block345UpperMerge00Part0062.source,
    BlockSource345UpperRows124Count001.source,
    BlockSource345UpperRows125Count001.source,
    Block345UpperMerge00Part0063.source,
    BlockSource345UpperRows126Count001.source,
    BlockSource345UpperRows127Count001.source]

private theorem sourceBlock345UpperMerge04Part0003 :
    termSlice 96 32 (by decide) = Block345UpperMerge04Part0003.source := by
  rw [Block345UpperMerge04Part0003.source,
    termSlice_append 96 16 16 (by decide),
    sourceBlock345UpperMerge03Part0006, sourceBlock345UpperMerge03Part0007]

private theorem sourceBlock345UpperMerge05Part0001 :
    termSlice 64 64 (by decide) = Block345UpperMerge05Part0001.source := by
  rw [Block345UpperMerge05Part0001.source,
    termSlice_append 64 32 32 (by decide),
    sourceBlock345UpperMerge04Part0002, sourceBlock345UpperMerge04Part0003]

private theorem sourceBlock345UpperMerge06Part0000 :
    termSlice 0 128 (by decide) = Block345UpperMerge06Part0000.source := by
  rw [Block345UpperMerge06Part0000.source,
    termSlice_append 0 64 64 (by decide),
    sourceBlock345UpperMerge05Part0000, sourceBlock345UpperMerge05Part0001]

private theorem sourceBlock345UpperMerge03Part0008 :
    termSlice 128 16 (by decide) = Block345UpperMerge03Part0008.source := by
  rw [termSlice_append 128 1 15 (by decide),
    termSlice_append 129 1 14 (by decide),
    termSlice_append 130 1 13 (by decide),
    termSlice_append 131 1 12 (by decide),
    termSlice_append 132 1 11 (by decide),
    termSlice_append 133 1 10 (by decide),
    termSlice_append 134 1 9 (by decide),
    termSlice_append 135 1 8 (by decide),
    termSlice_append 136 1 7 (by decide),
    termSlice_append 137 1 6 (by decide),
    termSlice_append 138 1 5 (by decide),
    termSlice_append 139 1 4 (by decide),
    termSlice_append 140 1 3 (by decide),
    termSlice_append 141 1 2 (by decide),
    termSlice_append 142 1 1 (by decide)]
  simp only [List.append_assoc,
    Block345UpperMerge03Part0008.source,
    Block345UpperMerge02Part0016.source,
    Block345UpperMerge01Part0032.source,
    Block345UpperMerge00Part0064.source,
    BlockSource345UpperRows128Count001.source,
    BlockSource345UpperRows129Count001.source,
    Block345UpperMerge00Part0065.source,
    BlockSource345UpperRows130Count001.source,
    BlockSource345UpperRows131Count001.source,
    Block345UpperMerge01Part0033.source,
    Block345UpperMerge00Part0066.source,
    BlockSource345UpperRows132Count001.source,
    BlockSource345UpperRows133Count001.source,
    Block345UpperMerge00Part0067.source,
    BlockSource345UpperRows134Count001.source,
    BlockSource345UpperRows135Count001.source,
    Block345UpperMerge02Part0017.source,
    Block345UpperMerge01Part0034.source,
    Block345UpperMerge00Part0068.source,
    BlockSource345UpperRows136Count001.source,
    BlockSource345UpperRows137Count001.source,
    Block345UpperMerge00Part0069.source,
    BlockSource345UpperRows138Count001.source,
    BlockSource345UpperRows139Count001.source,
    Block345UpperMerge01Part0035.source,
    Block345UpperMerge00Part0070.source,
    BlockSource345UpperRows140Count001.source,
    BlockSource345UpperRows141Count001.source,
    Block345UpperMerge00Part0071.source,
    BlockSource345UpperRows142Count001.source,
    BlockSource345UpperRows143Count001.source]

private theorem sourceBlock345UpperMerge03Part0009 :
    termSlice 144 16 (by decide) = Block345UpperMerge03Part0009.source := by
  rw [termSlice_append 144 1 15 (by decide),
    termSlice_append 145 1 14 (by decide),
    termSlice_append 146 1 13 (by decide),
    termSlice_append 147 1 12 (by decide),
    termSlice_append 148 1 11 (by decide),
    termSlice_append 149 1 10 (by decide),
    termSlice_append 150 1 9 (by decide),
    termSlice_append 151 1 8 (by decide),
    termSlice_append 152 1 7 (by decide),
    termSlice_append 153 1 6 (by decide),
    termSlice_append 154 1 5 (by decide),
    termSlice_append 155 1 4 (by decide),
    termSlice_append 156 1 3 (by decide),
    termSlice_append 157 1 2 (by decide),
    termSlice_append 158 1 1 (by decide)]
  simp only [List.append_assoc,
    Block345UpperMerge03Part0009.source,
    Block345UpperMerge02Part0018.source,
    Block345UpperMerge01Part0036.source,
    Block345UpperMerge00Part0072.source,
    BlockSource345UpperRows144Count001.source,
    BlockSource345UpperRows145Count001.source,
    Block345UpperMerge00Part0073.source,
    BlockSource345UpperRows146Count001.source,
    BlockSource345UpperRows147Count001.source,
    Block345UpperMerge01Part0037.source,
    Block345UpperMerge00Part0074.source,
    BlockSource345UpperRows148Count001.source,
    BlockSource345UpperRows149Count001.source,
    Block345UpperMerge00Part0075.source,
    BlockSource345UpperRows150Count001.source,
    BlockSource345UpperRows151Count001.source,
    Block345UpperMerge02Part0019.source,
    Block345UpperMerge01Part0038.source,
    Block345UpperMerge00Part0076.source,
    BlockSource345UpperRows152Count001.source,
    BlockSource345UpperRows153Count001.source,
    Block345UpperMerge00Part0077.source,
    BlockSource345UpperRows154Count001.source,
    BlockSource345UpperRows155Count001.source,
    Block345UpperMerge01Part0039.source,
    Block345UpperMerge00Part0078.source,
    BlockSource345UpperRows156Count001.source,
    BlockSource345UpperRows157Count001.source,
    Block345UpperMerge00Part0079.source,
    BlockSource345UpperRows158Count001.source,
    BlockSource345UpperRows159Count001.source]

private theorem sourceBlock345UpperMerge04Part0004 :
    termSlice 128 32 (by decide) = Block345UpperMerge04Part0004.source := by
  rw [Block345UpperMerge04Part0004.source,
    termSlice_append 128 16 16 (by decide),
    sourceBlock345UpperMerge03Part0008, sourceBlock345UpperMerge03Part0009]

private theorem sourceBlock345UpperMerge03Part0010 :
    termSlice 160 16 (by decide) = Block345UpperMerge03Part0010.source := by
  rw [termSlice_append 160 1 15 (by decide),
    termSlice_append 161 1 14 (by decide),
    termSlice_append 162 1 13 (by decide),
    termSlice_append 163 1 12 (by decide),
    termSlice_append 164 1 11 (by decide),
    termSlice_append 165 1 10 (by decide),
    termSlice_append 166 1 9 (by decide),
    termSlice_append 167 1 8 (by decide),
    termSlice_append 168 1 7 (by decide),
    termSlice_append 169 1 6 (by decide),
    termSlice_append 170 1 5 (by decide),
    termSlice_append 171 1 4 (by decide),
    termSlice_append 172 1 3 (by decide),
    termSlice_append 173 1 2 (by decide),
    termSlice_append 174 1 1 (by decide)]
  simp only [List.append_assoc,
    Block345UpperMerge03Part0010.source,
    Block345UpperMerge02Part0020.source,
    Block345UpperMerge01Part0040.source,
    Block345UpperMerge00Part0080.source,
    BlockSource345UpperRows160Count001.source,
    BlockSource345UpperRows161Count001.source,
    Block345UpperMerge00Part0081.source,
    BlockSource345UpperRows162Count001.source,
    BlockSource345UpperRows163Count001.source,
    Block345UpperMerge01Part0041.source,
    Block345UpperMerge00Part0082.source,
    BlockSource345UpperRows164Count001.source,
    BlockSource345UpperRows165Count001.source,
    Block345UpperMerge00Part0083.source,
    BlockSource345UpperRows166Count001.source,
    BlockSource345UpperRows167Count001.source,
    Block345UpperMerge02Part0021.source,
    Block345UpperMerge01Part0042.source,
    Block345UpperMerge00Part0084.source,
    BlockSource345UpperRows168Count001.source,
    BlockSource345UpperRows169Count001.source,
    Block345UpperMerge00Part0085.source,
    BlockSource345UpperRows170Count001.source,
    BlockSource345UpperRows171Count001.source,
    Block345UpperMerge01Part0043.source,
    Block345UpperMerge00Part0086.source,
    BlockSource345UpperRows172Count001.source,
    BlockSource345UpperRows173Count001.source,
    Block345UpperMerge00Part0087.source,
    BlockSource345UpperRows174Count001.source,
    BlockSource345UpperRows175Count001.source]

private theorem sourceBlock345UpperMerge03Part0011 :
    termSlice 176 16 (by decide) = Block345UpperMerge03Part0011.source := by
  rw [termSlice_append 176 1 15 (by decide),
    termSlice_append 177 1 14 (by decide),
    termSlice_append 178 1 13 (by decide),
    termSlice_append 179 1 12 (by decide),
    termSlice_append 180 1 11 (by decide),
    termSlice_append 181 1 10 (by decide),
    termSlice_append 182 1 9 (by decide),
    termSlice_append 183 1 8 (by decide),
    termSlice_append 184 1 7 (by decide),
    termSlice_append 185 1 6 (by decide),
    termSlice_append 186 1 5 (by decide),
    termSlice_append 187 1 4 (by decide),
    termSlice_append 188 1 3 (by decide),
    termSlice_append 189 1 2 (by decide),
    termSlice_append 190 1 1 (by decide)]
  simp only [List.append_assoc,
    Block345UpperMerge03Part0011.source,
    Block345UpperMerge02Part0022.source,
    Block345UpperMerge01Part0044.source,
    Block345UpperMerge00Part0088.source,
    BlockSource345UpperRows176Count001.source,
    BlockSource345UpperRows177Count001.source,
    Block345UpperMerge00Part0089.source,
    BlockSource345UpperRows178Count001.source,
    BlockSource345UpperRows179Count001.source,
    Block345UpperMerge01Part0045.source,
    Block345UpperMerge00Part0090.source,
    BlockSource345UpperRows180Count001.source,
    BlockSource345UpperRows181Count001.source,
    Block345UpperMerge00Part0091.source,
    BlockSource345UpperRows182Count001.source,
    BlockSource345UpperRows183Count001.source,
    Block345UpperMerge02Part0023.source,
    Block345UpperMerge01Part0046.source,
    Block345UpperMerge00Part0092.source,
    BlockSource345UpperRows184Count001.source,
    BlockSource345UpperRows185Count001.source,
    Block345UpperMerge00Part0093.source,
    BlockSource345UpperRows186Count001.source,
    BlockSource345UpperRows187Count001.source,
    Block345UpperMerge01Part0047.source,
    Block345UpperMerge00Part0094.source,
    BlockSource345UpperRows188Count001.source,
    BlockSource345UpperRows189Count001.source,
    Block345UpperMerge00Part0095.source,
    BlockSource345UpperRows190Count001.source,
    BlockSource345UpperRows191Count001.source]

private theorem sourceBlock345UpperMerge04Part0005 :
    termSlice 160 32 (by decide) = Block345UpperMerge04Part0005.source := by
  rw [Block345UpperMerge04Part0005.source,
    termSlice_append 160 16 16 (by decide),
    sourceBlock345UpperMerge03Part0010, sourceBlock345UpperMerge03Part0011]

private theorem sourceBlock345UpperMerge05Part0002 :
    termSlice 128 64 (by decide) = Block345UpperMerge05Part0002.source := by
  rw [Block345UpperMerge05Part0002.source,
    termSlice_append 128 32 32 (by decide),
    sourceBlock345UpperMerge04Part0004, sourceBlock345UpperMerge04Part0005]

private theorem sourceBlock345UpperMerge03Part0012 :
    termSlice 192 16 (by decide) = Block345UpperMerge03Part0012.source := by
  rw [termSlice_append 192 1 15 (by decide),
    termSlice_append 193 1 14 (by decide),
    termSlice_append 194 1 13 (by decide),
    termSlice_append 195 1 12 (by decide),
    termSlice_append 196 1 11 (by decide),
    termSlice_append 197 1 10 (by decide),
    termSlice_append 198 1 9 (by decide),
    termSlice_append 199 1 8 (by decide),
    termSlice_append 200 1 7 (by decide),
    termSlice_append 201 1 6 (by decide),
    termSlice_append 202 1 5 (by decide),
    termSlice_append 203 1 4 (by decide),
    termSlice_append 204 1 3 (by decide),
    termSlice_append 205 1 2 (by decide),
    termSlice_append 206 1 1 (by decide)]
  simp only [List.append_assoc,
    Block345UpperMerge03Part0012.source,
    Block345UpperMerge02Part0024.source,
    Block345UpperMerge01Part0048.source,
    Block345UpperMerge00Part0096.source,
    BlockSource345UpperRows192Count001.source,
    BlockSource345UpperRows193Count001.source,
    Block345UpperMerge00Part0097.source,
    BlockSource345UpperRows194Count001.source,
    BlockSource345UpperRows195Count001.source,
    Block345UpperMerge01Part0049.source,
    Block345UpperMerge00Part0098.source,
    BlockSource345UpperRows196Count001.source,
    BlockSource345UpperRows197Count001.source,
    Block345UpperMerge00Part0099.source,
    BlockSource345UpperRows198Count001.source,
    BlockSource345UpperRows199Count001.source,
    Block345UpperMerge02Part0025.source,
    Block345UpperMerge01Part0050.source,
    Block345UpperMerge00Part0100.source,
    BlockSource345UpperRows200Count001.source,
    BlockSource345UpperRows201Count001.source,
    Block345UpperMerge00Part0101.source,
    BlockSource345UpperRows202Count001.source,
    BlockSource345UpperRows203Count001.source,
    Block345UpperMerge01Part0051.source,
    Block345UpperMerge00Part0102.source,
    BlockSource345UpperRows204Count001.source,
    BlockSource345UpperRows205Count001.source,
    Block345UpperMerge00Part0103.source,
    BlockSource345UpperRows206Count001.source,
    BlockSource345UpperRows207Count001.source]

private theorem sourceBlock345UpperMerge03Part0013 :
    termSlice 208 16 (by decide) = Block345UpperMerge03Part0013.source := by
  rw [termSlice_append 208 1 15 (by decide),
    termSlice_append 209 1 14 (by decide),
    termSlice_append 210 1 13 (by decide),
    termSlice_append 211 1 12 (by decide),
    termSlice_append 212 1 11 (by decide),
    termSlice_append 213 1 10 (by decide),
    termSlice_append 214 1 9 (by decide),
    termSlice_append 215 1 8 (by decide),
    termSlice_append 216 1 7 (by decide),
    termSlice_append 217 1 6 (by decide),
    termSlice_append 218 1 5 (by decide),
    termSlice_append 219 1 4 (by decide),
    termSlice_append 220 1 3 (by decide),
    termSlice_append 221 1 2 (by decide),
    termSlice_append 222 1 1 (by decide)]
  simp only [List.append_assoc,
    Block345UpperMerge03Part0013.source,
    Block345UpperMerge02Part0026.source,
    Block345UpperMerge01Part0052.source,
    Block345UpperMerge00Part0104.source,
    BlockSource345UpperRows208Count001.source,
    BlockSource345UpperRows209Count001.source,
    Block345UpperMerge00Part0105.source,
    BlockSource345UpperRows210Count001.source,
    BlockSource345UpperRows211Count001.source,
    Block345UpperMerge01Part0053.source,
    Block345UpperMerge00Part0106.source,
    BlockSource345UpperRows212Count001.source,
    BlockSource345UpperRows213Count001.source,
    Block345UpperMerge00Part0107.source,
    BlockSource345UpperRows214Count001.source,
    BlockSource345UpperRows215Count001.source,
    Block345UpperMerge02Part0027.source,
    Block345UpperMerge01Part0054.source,
    Block345UpperMerge00Part0108.source,
    BlockSource345UpperRows216Count001.source,
    BlockSource345UpperRows217Count001.source,
    Block345UpperMerge00Part0109.source,
    BlockSource345UpperRows218Count001.source,
    BlockSource345UpperRows219Count001.source,
    Block345UpperMerge01Part0055.source,
    Block345UpperMerge00Part0110.source,
    BlockSource345UpperRows220Count001.source,
    BlockSource345UpperRows221Count001.source,
    Block345UpperMerge00Part0111.source,
    BlockSource345UpperRows222Count001.source,
    BlockSource345UpperRows223Count001.source]

private theorem sourceBlock345UpperMerge04Part0006 :
    termSlice 192 32 (by decide) = Block345UpperMerge04Part0006.source := by
  rw [Block345UpperMerge04Part0006.source,
    termSlice_append 192 16 16 (by decide),
    sourceBlock345UpperMerge03Part0012, sourceBlock345UpperMerge03Part0013]

private theorem sourceBlock345UpperMerge03Part0014 :
    termSlice 224 16 (by decide) = Block345UpperMerge03Part0014.source := by
  rw [termSlice_append 224 1 15 (by decide),
    termSlice_append 225 1 14 (by decide),
    termSlice_append 226 1 13 (by decide),
    termSlice_append 227 1 12 (by decide),
    termSlice_append 228 1 11 (by decide),
    termSlice_append 229 1 10 (by decide),
    termSlice_append 230 1 9 (by decide),
    termSlice_append 231 1 8 (by decide),
    termSlice_append 232 1 7 (by decide),
    termSlice_append 233 1 6 (by decide),
    termSlice_append 234 1 5 (by decide),
    termSlice_append 235 1 4 (by decide),
    termSlice_append 236 1 3 (by decide),
    termSlice_append 237 1 2 (by decide),
    termSlice_append 238 1 1 (by decide)]
  simp only [List.append_assoc,
    Block345UpperMerge03Part0014.source,
    Block345UpperMerge02Part0028.source,
    Block345UpperMerge01Part0056.source,
    Block345UpperMerge00Part0112.source,
    BlockSource345UpperRows224Count001.source,
    BlockSource345UpperRows225Count001.source,
    Block345UpperMerge00Part0113.source,
    BlockSource345UpperRows226Count001.source,
    BlockSource345UpperRows227Count001.source,
    Block345UpperMerge01Part0057.source,
    Block345UpperMerge00Part0114.source,
    BlockSource345UpperRows228Count001.source,
    BlockSource345UpperRows229Count001.source,
    Block345UpperMerge00Part0115.source,
    BlockSource345UpperRows230Count001.source,
    BlockSource345UpperRows231Count001.source,
    Block345UpperMerge02Part0029.source,
    Block345UpperMerge01Part0058.source,
    Block345UpperMerge00Part0116.source,
    BlockSource345UpperRows232Count001.source,
    BlockSource345UpperRows233Count001.source,
    Block345UpperMerge00Part0117.source,
    BlockSource345UpperRows234Count001.source,
    BlockSource345UpperRows235Count001.source,
    Block345UpperMerge01Part0059.source,
    Block345UpperMerge00Part0118.source,
    BlockSource345UpperRows236Count001.source,
    BlockSource345UpperRows237Count001.source,
    Block345UpperMerge00Part0119.source,
    BlockSource345UpperRows238Count001.source,
    BlockSource345UpperRows239Count001.source]

private theorem sourceBlock345UpperMerge03Part0015 :
    termSlice 240 16 (by decide) = Block345UpperMerge03Part0015.source := by
  rw [termSlice_append 240 1 15 (by decide),
    termSlice_append 241 1 14 (by decide),
    termSlice_append 242 1 13 (by decide),
    termSlice_append 243 1 12 (by decide),
    termSlice_append 244 1 11 (by decide),
    termSlice_append 245 1 10 (by decide),
    termSlice_append 246 1 9 (by decide),
    termSlice_append 247 1 8 (by decide),
    termSlice_append 248 1 7 (by decide),
    termSlice_append 249 1 6 (by decide),
    termSlice_append 250 1 5 (by decide),
    termSlice_append 251 1 4 (by decide),
    termSlice_append 252 1 3 (by decide),
    termSlice_append 253 1 2 (by decide),
    termSlice_append 254 1 1 (by decide)]
  simp only [List.append_assoc,
    Block345UpperMerge03Part0015.source,
    Block345UpperMerge02Part0030.source,
    Block345UpperMerge01Part0060.source,
    Block345UpperMerge00Part0120.source,
    BlockSource345UpperRows240Count001.source,
    BlockSource345UpperRows241Count001.source,
    Block345UpperMerge00Part0121.source,
    BlockSource345UpperRows242Count001.source,
    BlockSource345UpperRows243Count001.source,
    Block345UpperMerge01Part0061.source,
    Block345UpperMerge00Part0122.source,
    BlockSource345UpperRows244Count001.source,
    BlockSource345UpperRows245Count001.source,
    Block345UpperMerge00Part0123.source,
    BlockSource345UpperRows246Count001.source,
    BlockSource345UpperRows247Count001.source,
    Block345UpperMerge02Part0031.source,
    Block345UpperMerge01Part0062.source,
    Block345UpperMerge00Part0124.source,
    BlockSource345UpperRows248Count001.source,
    BlockSource345UpperRows249Count001.source,
    Block345UpperMerge00Part0125.source,
    BlockSource345UpperRows250Count001.source,
    BlockSource345UpperRows251Count001.source,
    Block345UpperMerge01Part0063.source,
    Block345UpperMerge00Part0126.source,
    BlockSource345UpperRows252Count001.source,
    BlockSource345UpperRows253Count001.source,
    Block345UpperMerge00Part0127.source,
    BlockSource345UpperRows254Count001.source,
    BlockSource345UpperRows255Count001.source]

private theorem sourceBlock345UpperMerge04Part0007 :
    termSlice 224 32 (by decide) = Block345UpperMerge04Part0007.source := by
  rw [Block345UpperMerge04Part0007.source,
    termSlice_append 224 16 16 (by decide),
    sourceBlock345UpperMerge03Part0014, sourceBlock345UpperMerge03Part0015]

private theorem sourceBlock345UpperMerge05Part0003 :
    termSlice 192 64 (by decide) = Block345UpperMerge05Part0003.source := by
  rw [Block345UpperMerge05Part0003.source,
    termSlice_append 192 32 32 (by decide),
    sourceBlock345UpperMerge04Part0006, sourceBlock345UpperMerge04Part0007]

private theorem sourceBlock345UpperMerge06Part0001 :
    termSlice 128 128 (by decide) = Block345UpperMerge06Part0001.source := by
  rw [Block345UpperMerge06Part0001.source,
    termSlice_append 128 64 64 (by decide),
    sourceBlock345UpperMerge05Part0002, sourceBlock345UpperMerge05Part0003]

private theorem sourceBlock345UpperMerge07Part0000 :
    termSlice 0 256 (by decide) = Block345UpperMerge07Part0000.source := by
  rw [Block345UpperMerge07Part0000.source,
    termSlice_append 0 128 128 (by decide),
    sourceBlock345UpperMerge06Part0000, sourceBlock345UpperMerge06Part0001]

private theorem sourceBlock345UpperMerge03Part0016 :
    termSlice 256 16 (by decide) = Block345UpperMerge03Part0016.source := by
  rw [termSlice_append 256 1 15 (by decide),
    termSlice_append 257 1 14 (by decide),
    termSlice_append 258 1 13 (by decide),
    termSlice_append 259 1 12 (by decide),
    termSlice_append 260 1 11 (by decide),
    termSlice_append 261 1 10 (by decide),
    termSlice_append 262 1 9 (by decide),
    termSlice_append 263 1 8 (by decide),
    termSlice_append 264 1 7 (by decide),
    termSlice_append 265 1 6 (by decide),
    termSlice_append 266 1 5 (by decide),
    termSlice_append 267 1 4 (by decide),
    termSlice_append 268 1 3 (by decide),
    termSlice_append 269 1 2 (by decide),
    termSlice_append 270 1 1 (by decide)]
  simp only [List.append_assoc,
    Block345UpperMerge03Part0016.source,
    Block345UpperMerge02Part0032.source,
    Block345UpperMerge01Part0064.source,
    Block345UpperMerge00Part0128.source,
    BlockSource345UpperRows256Count001.source,
    BlockSource345UpperRows257Count001.source,
    Block345UpperMerge00Part0129.source,
    BlockSource345UpperRows258Count001.source,
    BlockSource345UpperRows259Count001.source,
    Block345UpperMerge01Part0065.source,
    Block345UpperMerge00Part0130.source,
    BlockSource345UpperRows260Count001.source,
    BlockSource345UpperRows261Count001.source,
    Block345UpperMerge00Part0131.source,
    BlockSource345UpperRows262Count001.source,
    BlockSource345UpperRows263Count001.source,
    Block345UpperMerge02Part0033.source,
    Block345UpperMerge01Part0066.source,
    Block345UpperMerge00Part0132.source,
    BlockSource345UpperRows264Count001.source,
    BlockSource345UpperRows265Count001.source,
    Block345UpperMerge00Part0133.source,
    BlockSource345UpperRows266Count001.source,
    BlockSource345UpperRows267Count001.source,
    Block345UpperMerge01Part0067.source,
    Block345UpperMerge00Part0134.source,
    BlockSource345UpperRows268Count001.source,
    BlockSource345UpperRows269Count001.source,
    Block345UpperMerge00Part0135.source,
    BlockSource345UpperRows270Count001.source,
    BlockSource345UpperRows271Count001.source]

private theorem sourceBlock345UpperMerge03Part0017 :
    termSlice 272 16 (by decide) = Block345UpperMerge03Part0017.source := by
  rw [termSlice_append 272 1 15 (by decide),
    termSlice_append 273 1 14 (by decide),
    termSlice_append 274 1 13 (by decide),
    termSlice_append 275 1 12 (by decide),
    termSlice_append 276 1 11 (by decide),
    termSlice_append 277 1 10 (by decide),
    termSlice_append 278 1 9 (by decide),
    termSlice_append 279 1 8 (by decide),
    termSlice_append 280 1 7 (by decide),
    termSlice_append 281 1 6 (by decide),
    termSlice_append 282 1 5 (by decide),
    termSlice_append 283 1 4 (by decide),
    termSlice_append 284 1 3 (by decide),
    termSlice_append 285 1 2 (by decide),
    termSlice_append 286 1 1 (by decide)]
  simp only [List.append_assoc,
    Block345UpperMerge03Part0017.source,
    Block345UpperMerge02Part0034.source,
    Block345UpperMerge01Part0068.source,
    Block345UpperMerge00Part0136.source,
    BlockSource345UpperRows272Count001.source,
    BlockSource345UpperRows273Count001.source,
    Block345UpperMerge00Part0137.source,
    BlockSource345UpperRows274Count001.source,
    BlockSource345UpperRows275Count001.source,
    Block345UpperMerge01Part0069.source,
    Block345UpperMerge00Part0138.source,
    BlockSource345UpperRows276Count001.source,
    BlockSource345UpperRows277Count001.source,
    Block345UpperMerge00Part0139.source,
    BlockSource345UpperRows278Count001.source,
    BlockSource345UpperRows279Count001.source,
    Block345UpperMerge02Part0035.source,
    Block345UpperMerge01Part0070.source,
    Block345UpperMerge00Part0140.source,
    BlockSource345UpperRows280Count001.source,
    BlockSource345UpperRows281Count001.source,
    Block345UpperMerge00Part0141.source,
    BlockSource345UpperRows282Count001.source,
    BlockSource345UpperRows283Count001.source,
    Block345UpperMerge01Part0071.source,
    Block345UpperMerge00Part0142.source,
    BlockSource345UpperRows284Count001.source,
    BlockSource345UpperRows285Count001.source,
    Block345UpperMerge00Part0143.source,
    BlockSource345UpperRows286Count001.source,
    BlockSource345UpperRows287Count001.source]

private theorem sourceBlock345UpperMerge04Part0008 :
    termSlice 256 32 (by decide) = Block345UpperMerge04Part0008.source := by
  rw [Block345UpperMerge04Part0008.source,
    termSlice_append 256 16 16 (by decide),
    sourceBlock345UpperMerge03Part0016, sourceBlock345UpperMerge03Part0017]

private theorem sourceBlock345UpperMerge03Part0018 :
    termSlice 288 16 (by decide) = Block345UpperMerge03Part0018.source := by
  rw [termSlice_append 288 1 15 (by decide),
    termSlice_append 289 1 14 (by decide),
    termSlice_append 290 1 13 (by decide),
    termSlice_append 291 1 12 (by decide),
    termSlice_append 292 1 11 (by decide),
    termSlice_append 293 1 10 (by decide),
    termSlice_append 294 1 9 (by decide),
    termSlice_append 295 1 8 (by decide),
    termSlice_append 296 1 7 (by decide),
    termSlice_append 297 1 6 (by decide),
    termSlice_append 298 1 5 (by decide),
    termSlice_append 299 1 4 (by decide),
    termSlice_append 300 1 3 (by decide),
    termSlice_append 301 1 2 (by decide),
    termSlice_append 302 1 1 (by decide)]
  simp only [List.append_assoc,
    Block345UpperMerge03Part0018.source,
    Block345UpperMerge02Part0036.source,
    Block345UpperMerge01Part0072.source,
    Block345UpperMerge00Part0144.source,
    BlockSource345UpperRows288Count001.source,
    BlockSource345UpperRows289Count001.source,
    Block345UpperMerge00Part0145.source,
    BlockSource345UpperRows290Count001.source,
    BlockSource345UpperRows291Count001.source,
    Block345UpperMerge01Part0073.source,
    Block345UpperMerge00Part0146.source,
    BlockSource345UpperRows292Count001.source,
    BlockSource345UpperRows293Count001.source,
    Block345UpperMerge00Part0147.source,
    BlockSource345UpperRows294Count001.source,
    BlockSource345UpperRows295Count001.source,
    Block345UpperMerge02Part0037.source,
    Block345UpperMerge01Part0074.source,
    Block345UpperMerge00Part0148.source,
    BlockSource345UpperRows296Count001.source,
    BlockSource345UpperRows297Count001.source,
    Block345UpperMerge00Part0149.source,
    BlockSource345UpperRows298Count001.source,
    BlockSource345UpperRows299Count001.source,
    Block345UpperMerge01Part0075.source,
    Block345UpperMerge00Part0150.source,
    BlockSource345UpperRows300Count001.source,
    BlockSource345UpperRows301Count001.source,
    Block345UpperMerge00Part0151.source,
    BlockSource345UpperRows302Count001.source,
    BlockSource345UpperRows303Count001.source]

private theorem sourceBlock345UpperMerge03Part0019 :
    termSlice 304 16 (by decide) = Block345UpperMerge03Part0019.source := by
  rw [termSlice_append 304 1 15 (by decide),
    termSlice_append 305 1 14 (by decide),
    termSlice_append 306 1 13 (by decide),
    termSlice_append 307 1 12 (by decide),
    termSlice_append 308 1 11 (by decide),
    termSlice_append 309 1 10 (by decide),
    termSlice_append 310 1 9 (by decide),
    termSlice_append 311 1 8 (by decide),
    termSlice_append 312 1 7 (by decide),
    termSlice_append 313 1 6 (by decide),
    termSlice_append 314 1 5 (by decide),
    termSlice_append 315 1 4 (by decide),
    termSlice_append 316 1 3 (by decide),
    termSlice_append 317 1 2 (by decide),
    termSlice_append 318 1 1 (by decide)]
  simp only [List.append_assoc,
    Block345UpperMerge03Part0019.source,
    Block345UpperMerge02Part0038.source,
    Block345UpperMerge01Part0076.source,
    Block345UpperMerge00Part0152.source,
    BlockSource345UpperRows304Count001.source,
    BlockSource345UpperRows305Count001.source,
    Block345UpperMerge00Part0153.source,
    BlockSource345UpperRows306Count001.source,
    BlockSource345UpperRows307Count001.source,
    Block345UpperMerge01Part0077.source,
    Block345UpperMerge00Part0154.source,
    BlockSource345UpperRows308Count001.source,
    BlockSource345UpperRows309Count001.source,
    Block345UpperMerge00Part0155.source,
    BlockSource345UpperRows310Count001.source,
    BlockSource345UpperRows311Count001.source,
    Block345UpperMerge02Part0039.source,
    Block345UpperMerge01Part0078.source,
    Block345UpperMerge00Part0156.source,
    BlockSource345UpperRows312Count001.source,
    BlockSource345UpperRows313Count001.source,
    Block345UpperMerge00Part0157.source,
    BlockSource345UpperRows314Count001.source,
    BlockSource345UpperRows315Count001.source,
    Block345UpperMerge01Part0079.source,
    Block345UpperMerge00Part0158.source,
    BlockSource345UpperRows316Count001.source,
    BlockSource345UpperRows317Count001.source,
    Block345UpperMerge00Part0159.source,
    BlockSource345UpperRows318Count001.source,
    BlockSource345UpperRows319Count001.source]

private theorem sourceBlock345UpperMerge04Part0009 :
    termSlice 288 32 (by decide) = Block345UpperMerge04Part0009.source := by
  rw [Block345UpperMerge04Part0009.source,
    termSlice_append 288 16 16 (by decide),
    sourceBlock345UpperMerge03Part0018, sourceBlock345UpperMerge03Part0019]

private theorem sourceBlock345UpperMerge05Part0004 :
    termSlice 256 64 (by decide) = Block345UpperMerge05Part0004.source := by
  rw [Block345UpperMerge05Part0004.source,
    termSlice_append 256 32 32 (by decide),
    sourceBlock345UpperMerge04Part0008, sourceBlock345UpperMerge04Part0009]

private theorem sourceBlock345UpperMerge04Part0010 :
    termSlice 320 19 (by decide) = Block345UpperMerge04Part0010.source := by
  rw [termSlice_append 320 1 18 (by decide),
    termSlice_append 321 1 17 (by decide),
    termSlice_append 322 1 16 (by decide),
    termSlice_append 323 1 15 (by decide),
    termSlice_append 324 1 14 (by decide),
    termSlice_append 325 1 13 (by decide),
    termSlice_append 326 1 12 (by decide),
    termSlice_append 327 1 11 (by decide),
    termSlice_append 328 1 10 (by decide),
    termSlice_append 329 1 9 (by decide),
    termSlice_append 330 1 8 (by decide),
    termSlice_append 331 1 7 (by decide),
    termSlice_append 332 1 6 (by decide),
    termSlice_append 333 1 5 (by decide),
    termSlice_append 334 1 4 (by decide),
    termSlice_append 335 1 3 (by decide),
    termSlice_append 336 1 2 (by decide),
    termSlice_append 337 1 1 (by decide)]
  simp only [List.append_assoc,
    Block345UpperMerge04Part0010.source,
    Block345UpperMerge03Part0020.source,
    Block345UpperMerge02Part0040.source,
    Block345UpperMerge01Part0080.source,
    Block345UpperMerge00Part0160.source,
    BlockSource345UpperRows320Count001.source,
    BlockSource345UpperRows321Count001.source,
    Block345UpperMerge00Part0161.source,
    BlockSource345UpperRows322Count001.source,
    BlockSource345UpperRows323Count001.source,
    Block345UpperMerge01Part0081.source,
    Block345UpperMerge00Part0162.source,
    BlockSource345UpperRows324Count001.source,
    BlockSource345UpperRows325Count001.source,
    Block345UpperMerge00Part0163.source,
    BlockSource345UpperRows326Count001.source,
    BlockSource345UpperRows327Count001.source,
    Block345UpperMerge02Part0041.source,
    Block345UpperMerge01Part0082.source,
    Block345UpperMerge00Part0164.source,
    BlockSource345UpperRows328Count001.source,
    BlockSource345UpperRows329Count001.source,
    Block345UpperMerge00Part0165.source,
    BlockSource345UpperRows330Count001.source,
    BlockSource345UpperRows331Count001.source,
    Block345UpperMerge01Part0083.source,
    Block345UpperMerge00Part0166.source,
    BlockSource345UpperRows332Count001.source,
    BlockSource345UpperRows333Count001.source,
    Block345UpperMerge00Part0167.source,
    BlockSource345UpperRows334Count001.source,
    BlockSource345UpperRows335Count001.source,
    Block345UpperMerge01Part0084.source,
    Block345UpperMerge00Part0168.source,
    BlockSource345UpperRows336Count001.source,
    BlockSource345UpperRows337Count001.source,
    BlockSource345UpperRows338Count001.source]

private theorem sourceBlock345UpperMerge06Part0002 :
    termSlice 256 83 (by decide) = Block345UpperMerge06Part0002.source := by
  rw [Block345UpperMerge06Part0002.source,
    termSlice_append 256 64 19 (by decide),
    sourceBlock345UpperMerge05Part0004, sourceBlock345UpperMerge04Part0010]

private theorem sourceBlock345UpperMerge08Part0000 :
    termSlice 0 339 (by decide) = Block345UpperMerge08Part0000.source := by
  rw [Block345UpperMerge08Part0000.source,
    termSlice_append 0 256 83 (by decide),
    sourceBlock345UpperMerge07Part0000, sourceBlock345UpperMerge06Part0002]

theorem upperSourceEq : EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.terms =
    EN.Certificate.ReplayResidualRows.Block345UpperMerge08Part0000.source := by
  rw [← termSlice_full]
  exact sourceBlock345UpperMerge08Part0000

theorem checked : ReplayCoefficientsEq source rows := by
  refine
    EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.originalCoefficients.trans ?_
  rw [upperSourceEq]
  exact EN.Certificate.ReplayResidualRows.Block345UpperMerge08Part0000.checked

theorem keysMatch : ReplaySameKeys source rows := by
  refine EN.Certificate.ReplayOrbitCoefficients.Generated.UpperBlock345.originalKeys.trans ?_
  rw [upperSourceEq]
  exact EN.Certificate.ReplayResidualRows.Block345UpperMerge08Part0000.keysMatch

end EN.Certificate.ReplayResidualRows.BlockSource345
end
