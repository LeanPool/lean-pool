/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Block316Merge08Part0000

/-! Check a stage of collecting the remaining coefficients of the loss certificate. -/

@[expose] public section

section
namespace EN.Certificate.ReplayResidualRows.BlockSource316



/-- The weighted input terms for this certificate computation. -/
noncomputable def source : ReplayTerms := EN.Certificate.ReplayVerifiedBlock.Block316.terms
/-- The ordered weighted pattern rows for this part of the replay. -/
noncomputable def rows : ReplayTerms :=
    EN.Certificate.ReplayResidualRows.Block316Merge08Part0000.rows

open EN.Certificate.ReplayVerifiedBlock.Block316

/- Compose the verified row slices in order along the merge tree. -/
private theorem partitionFrom224 :
    termSlice 224 41 (by decide) =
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
    (termSlice 264 1 (by decide))))))))))))))))))))))))))))))))))))))))) := by
  rw [termSlice_append 224 1 40 (by decide),
    termSlice_append 225 1 39 (by decide),
    termSlice_append 226 1 38 (by decide),
    termSlice_append 227 1 37 (by decide),
    termSlice_append 228 1 36 (by decide),
    termSlice_append 229 1 35 (by decide),
    termSlice_append 230 1 34 (by decide),
    termSlice_append 231 1 33 (by decide),
    termSlice_append 232 1 32 (by decide),
    termSlice_append 233 1 31 (by decide),
    termSlice_append 234 1 30 (by decide),
    termSlice_append 235 1 29 (by decide),
    termSlice_append 236 1 28 (by decide),
    termSlice_append 237 1 27 (by decide),
    termSlice_append 238 1 26 (by decide),
    termSlice_append 239 1 25 (by decide),
    termSlice_append 240 1 24 (by decide),
    termSlice_append 241 1 23 (by decide),
    termSlice_append 242 1 22 (by decide),
    termSlice_append 243 1 21 (by decide),
    termSlice_append 244 1 20 (by decide),
    termSlice_append 245 1 19 (by decide),
    termSlice_append 246 1 18 (by decide),
    termSlice_append 247 1 17 (by decide),
    termSlice_append 248 1 16 (by decide),
    termSlice_append 249 1 15 (by decide),
    termSlice_append 250 1 14 (by decide),
    termSlice_append 251 1 13 (by decide),
    termSlice_append 252 1 12 (by decide),
    termSlice_append 253 1 11 (by decide),
    termSlice_append 254 1 10 (by decide),
    termSlice_append 255 1 9 (by decide),
    termSlice_append 256 1 8 (by decide),
    termSlice_append 257 1 7 (by decide),
    termSlice_append 258 1 6 (by decide),
    termSlice_append 259 1 5 (by decide),
    termSlice_append 260 1 4 (by decide),
    termSlice_append 261 1 3 (by decide),
    termSlice_append 262 1 2 (by decide),
    termSlice_append 263 1 1 (by decide)]

private theorem partitionFrom168 :
    termSlice 168 97 (by decide) =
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
    (termSlice 264 1 (by decide)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
      )))))))))))))))))))))))))))))))) := by
  rw [termSlice_append 168 1 96 (by decide),
    termSlice_append 169 1 95 (by decide),
    termSlice_append 170 1 94 (by decide),
    termSlice_append 171 1 93 (by decide),
    termSlice_append 172 1 92 (by decide),
    termSlice_append 173 1 91 (by decide),
    termSlice_append 174 1 90 (by decide),
    termSlice_append 175 1 89 (by decide),
    termSlice_append 176 1 88 (by decide),
    termSlice_append 177 1 87 (by decide),
    termSlice_append 178 1 86 (by decide),
    termSlice_append 179 1 85 (by decide),
    termSlice_append 180 1 84 (by decide),
    termSlice_append 181 1 83 (by decide),
    termSlice_append 182 1 82 (by decide),
    termSlice_append 183 1 81 (by decide),
    termSlice_append 184 1 80 (by decide),
    termSlice_append 185 1 79 (by decide),
    termSlice_append 186 1 78 (by decide),
    termSlice_append 187 1 77 (by decide),
    termSlice_append 188 1 76 (by decide),
    termSlice_append 189 1 75 (by decide),
    termSlice_append 190 1 74 (by decide),
    termSlice_append 191 1 73 (by decide),
    termSlice_append 192 1 72 (by decide),
    termSlice_append 193 1 71 (by decide),
    termSlice_append 194 1 70 (by decide),
    termSlice_append 195 1 69 (by decide),
    termSlice_append 196 1 68 (by decide),
    termSlice_append 197 1 67 (by decide),
    termSlice_append 198 1 66 (by decide),
    termSlice_append 199 1 65 (by decide),
    termSlice_append 200 1 64 (by decide),
    termSlice_append 201 1 63 (by decide),
    termSlice_append 202 1 62 (by decide),
    termSlice_append 203 1 61 (by decide),
    termSlice_append 204 1 60 (by decide),
    termSlice_append 205 1 59 (by decide),
    termSlice_append 206 1 58 (by decide),
    termSlice_append 207 1 57 (by decide),
    termSlice_append 208 1 56 (by decide),
    termSlice_append 209 1 55 (by decide),
    termSlice_append 210 1 54 (by decide),
    termSlice_append 211 1 53 (by decide),
    termSlice_append 212 1 52 (by decide),
    termSlice_append 213 1 51 (by decide),
    termSlice_append 214 1 50 (by decide),
    termSlice_append 215 1 49 (by decide),
    termSlice_append 216 1 48 (by decide),
    termSlice_append 217 1 47 (by decide),
    termSlice_append 218 1 46 (by decide),
    termSlice_append 219 1 45 (by decide),
    termSlice_append 220 1 44 (by decide),
    termSlice_append 221 1 43 (by decide),
    termSlice_append 222 1 42 (by decide),
    termSlice_append 223 1 41 (by decide),
    partitionFrom224]

private theorem partitionFrom112 :
    termSlice 112 153 (by decide) =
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
    (termSlice 264 1 (by decide)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
      ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
      )) := by
  rw [termSlice_append 112 1 152 (by decide),
    termSlice_append 113 1 151 (by decide),
    termSlice_append 114 1 150 (by decide),
    termSlice_append 115 1 149 (by decide),
    termSlice_append 116 1 148 (by decide),
    termSlice_append 117 1 147 (by decide),
    termSlice_append 118 1 146 (by decide),
    termSlice_append 119 1 145 (by decide),
    termSlice_append 120 1 144 (by decide),
    termSlice_append 121 1 143 (by decide),
    termSlice_append 122 1 142 (by decide),
    termSlice_append 123 1 141 (by decide),
    termSlice_append 124 1 140 (by decide),
    termSlice_append 125 1 139 (by decide),
    termSlice_append 126 1 138 (by decide),
    termSlice_append 127 1 137 (by decide),
    termSlice_append 128 1 136 (by decide),
    termSlice_append 129 1 135 (by decide),
    termSlice_append 130 1 134 (by decide),
    termSlice_append 131 1 133 (by decide),
    termSlice_append 132 1 132 (by decide),
    termSlice_append 133 1 131 (by decide),
    termSlice_append 134 1 130 (by decide),
    termSlice_append 135 1 129 (by decide),
    termSlice_append 136 1 128 (by decide),
    termSlice_append 137 1 127 (by decide),
    termSlice_append 138 1 126 (by decide),
    termSlice_append 139 1 125 (by decide),
    termSlice_append 140 1 124 (by decide),
    termSlice_append 141 1 123 (by decide),
    termSlice_append 142 1 122 (by decide),
    termSlice_append 143 1 121 (by decide),
    termSlice_append 144 1 120 (by decide),
    termSlice_append 145 1 119 (by decide),
    termSlice_append 146 1 118 (by decide),
    termSlice_append 147 1 117 (by decide),
    termSlice_append 148 1 116 (by decide),
    termSlice_append 149 1 115 (by decide),
    termSlice_append 150 1 114 (by decide),
    termSlice_append 151 1 113 (by decide),
    termSlice_append 152 1 112 (by decide),
    termSlice_append 153 1 111 (by decide),
    termSlice_append 154 1 110 (by decide),
    termSlice_append 155 1 109 (by decide),
    termSlice_append 156 1 108 (by decide),
    termSlice_append 157 1 107 (by decide),
    termSlice_append 158 1 106 (by decide),
    termSlice_append 159 1 105 (by decide),
    termSlice_append 160 1 104 (by decide),
    termSlice_append 161 1 103 (by decide),
    termSlice_append 162 1 102 (by decide),
    termSlice_append 163 1 101 (by decide),
    termSlice_append 164 1 100 (by decide),
    termSlice_append 165 1 99 (by decide),
    termSlice_append 166 1 98 (by decide),
    termSlice_append 167 1 97 (by decide),
    partitionFrom168]

private theorem partitionFrom056 :
    termSlice 56 209 (by decide) =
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
    (termSlice 264 1 (by decide)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
      ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
      )))))))))))))))))))))))))))))))))))))))))))))))))))))))))) := by
  rw [termSlice_append 56 1 208 (by decide),
    termSlice_append 57 1 207 (by decide),
    termSlice_append 58 1 206 (by decide),
    termSlice_append 59 1 205 (by decide),
    termSlice_append 60 1 204 (by decide),
    termSlice_append 61 1 203 (by decide),
    termSlice_append 62 1 202 (by decide),
    termSlice_append 63 1 201 (by decide),
    termSlice_append 64 1 200 (by decide),
    termSlice_append 65 1 199 (by decide),
    termSlice_append 66 1 198 (by decide),
    termSlice_append 67 1 197 (by decide),
    termSlice_append 68 1 196 (by decide),
    termSlice_append 69 1 195 (by decide),
    termSlice_append 70 1 194 (by decide),
    termSlice_append 71 1 193 (by decide),
    termSlice_append 72 1 192 (by decide),
    termSlice_append 73 1 191 (by decide),
    termSlice_append 74 1 190 (by decide),
    termSlice_append 75 1 189 (by decide),
    termSlice_append 76 1 188 (by decide),
    termSlice_append 77 1 187 (by decide),
    termSlice_append 78 1 186 (by decide),
    termSlice_append 79 1 185 (by decide),
    termSlice_append 80 1 184 (by decide),
    termSlice_append 81 1 183 (by decide),
    termSlice_append 82 1 182 (by decide),
    termSlice_append 83 1 181 (by decide),
    termSlice_append 84 1 180 (by decide),
    termSlice_append 85 1 179 (by decide),
    termSlice_append 86 1 178 (by decide),
    termSlice_append 87 1 177 (by decide),
    termSlice_append 88 1 176 (by decide),
    termSlice_append 89 1 175 (by decide),
    termSlice_append 90 1 174 (by decide),
    termSlice_append 91 1 173 (by decide),
    termSlice_append 92 1 172 (by decide),
    termSlice_append 93 1 171 (by decide),
    termSlice_append 94 1 170 (by decide),
    termSlice_append 95 1 169 (by decide),
    termSlice_append 96 1 168 (by decide),
    termSlice_append 97 1 167 (by decide),
    termSlice_append 98 1 166 (by decide),
    termSlice_append 99 1 165 (by decide),
    termSlice_append 100 1 164 (by decide),
    termSlice_append 101 1 163 (by decide),
    termSlice_append 102 1 162 (by decide),
    termSlice_append 103 1 161 (by decide),
    termSlice_append 104 1 160 (by decide),
    termSlice_append 105 1 159 (by decide),
    termSlice_append 106 1 158 (by decide),
    termSlice_append 107 1 157 (by decide),
    termSlice_append 108 1 156 (by decide),
    termSlice_append 109 1 155 (by decide),
    termSlice_append 110 1 154 (by decide),
    termSlice_append 111 1 153 (by decide),
    partitionFrom112]

theorem partition : EN.Certificate.ReplayVerifiedBlock.Block316.terms =
    EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 0 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 1 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 2 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 3 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 4 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 5 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 6 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 7 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 8 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 9 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 10 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 11 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 12 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 13 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 14 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 15 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 16 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 17 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 18 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 19 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 20 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 21 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 22 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 23 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 24 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 25 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 26 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 27 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 28 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 29 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 30 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 31 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 32 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 33 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 34 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 35 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 36 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 37 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 38 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 39 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 40 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 41 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 42 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 43 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 44 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 45 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 46 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 47 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 48 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 49 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 50 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 51 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 52 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 53 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 54 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 55 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 56 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 57 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 58 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 59 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 60 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 61 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 62 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 63 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 64 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 65 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 66 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 67 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 68 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 69 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 70 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 71 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 72 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 73 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 74 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 75 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 76 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 77 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 78 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 79 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 80 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 81 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 82 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 83 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 84 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 85 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 86 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 87 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 88 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 89 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 90 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 91 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 92 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 93 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 94 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 95 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 96 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 97 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 98 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 99 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 100 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 101 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 102 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 103 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 104 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 105 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 106 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 107 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 108 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 109 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 110 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 111 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 112 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 113 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 114 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 115 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 116 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 117 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 118 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 119 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 120 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 121 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 122 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 123 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 124 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 125 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 126 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 127 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 128 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 129 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 130 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 131 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 132 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 133 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 134 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 135 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 136 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 137 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 138 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 139 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 140 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 141 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 142 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 143 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 144 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 145 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 146 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 147 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 148 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 149 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 150 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 151 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 152 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 153 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 154 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 155 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 156 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 157 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 158 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 159 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 160 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 161 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 162 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 163 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 164 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 165 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 166 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 167 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 168 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 169 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 170 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 171 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 172 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 173 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 174 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 175 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 176 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 177 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 178 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 179 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 180 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 181 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 182 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 183 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 184 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 185 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 186 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 187 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 188 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 189 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 190 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 191 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 192 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 193 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 194 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 195 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 196 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 197 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 198 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 199 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 200 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 201 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 202 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 203 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 204 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 205 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 206 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 207 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 208 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 209 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 210 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 211 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 212 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 213 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 214 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 215 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 216 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 217 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 218 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 219 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 220 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 221 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 222 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 223 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 224 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 225 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 226 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 227 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 228 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 229 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 230 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 231 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 232 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 233 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 234 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 235 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 236 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 237 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 238 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 239 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 240 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 241 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 242 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 243 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 244 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 245 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 246 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 247 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 248 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 249 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 250 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 251 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 252 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 253 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 254 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 255 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 256 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 257 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 258 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 259 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 260 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 261 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 262 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 263 1 (by decide) ++
    (EN.Certificate.ReplayVerifiedBlock.Block316.termSlice 264 1 (by
      decide))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
        ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
        ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
        ))))))))))))))))))))) := by
  rw [← termSlice_full]
  rw [termSlice_append 0 1 264 (by decide),
    termSlice_append 1 1 263 (by decide),
    termSlice_append 2 1 262 (by decide),
    termSlice_append 3 1 261 (by decide),
    termSlice_append 4 1 260 (by decide),
    termSlice_append 5 1 259 (by decide),
    termSlice_append 6 1 258 (by decide),
    termSlice_append 7 1 257 (by decide),
    termSlice_append 8 1 256 (by decide),
    termSlice_append 9 1 255 (by decide),
    termSlice_append 10 1 254 (by decide),
    termSlice_append 11 1 253 (by decide),
    termSlice_append 12 1 252 (by decide),
    termSlice_append 13 1 251 (by decide),
    termSlice_append 14 1 250 (by decide),
    termSlice_append 15 1 249 (by decide),
    termSlice_append 16 1 248 (by decide),
    termSlice_append 17 1 247 (by decide),
    termSlice_append 18 1 246 (by decide),
    termSlice_append 19 1 245 (by decide),
    termSlice_append 20 1 244 (by decide),
    termSlice_append 21 1 243 (by decide),
    termSlice_append 22 1 242 (by decide),
    termSlice_append 23 1 241 (by decide),
    termSlice_append 24 1 240 (by decide),
    termSlice_append 25 1 239 (by decide),
    termSlice_append 26 1 238 (by decide),
    termSlice_append 27 1 237 (by decide),
    termSlice_append 28 1 236 (by decide),
    termSlice_append 29 1 235 (by decide),
    termSlice_append 30 1 234 (by decide),
    termSlice_append 31 1 233 (by decide),
    termSlice_append 32 1 232 (by decide),
    termSlice_append 33 1 231 (by decide),
    termSlice_append 34 1 230 (by decide),
    termSlice_append 35 1 229 (by decide),
    termSlice_append 36 1 228 (by decide),
    termSlice_append 37 1 227 (by decide),
    termSlice_append 38 1 226 (by decide),
    termSlice_append 39 1 225 (by decide),
    termSlice_append 40 1 224 (by decide),
    termSlice_append 41 1 223 (by decide),
    termSlice_append 42 1 222 (by decide),
    termSlice_append 43 1 221 (by decide),
    termSlice_append 44 1 220 (by decide),
    termSlice_append 45 1 219 (by decide),
    termSlice_append 46 1 218 (by decide),
    termSlice_append 47 1 217 (by decide),
    termSlice_append 48 1 216 (by decide),
    termSlice_append 49 1 215 (by decide),
    termSlice_append 50 1 214 (by decide),
    termSlice_append 51 1 213 (by decide),
    termSlice_append 52 1 212 (by decide),
    termSlice_append 53 1 211 (by decide),
    termSlice_append 54 1 210 (by decide),
    termSlice_append 55 1 209 (by decide),
    partitionFrom056]

private theorem sourceBlock316Merge03Part0000 :
    termSlice 0 16 (by decide) = Block316Merge03Part0000.source := by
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
    Block316Merge03Part0000.source,
    Block316Merge02Part0000.source,
    Block316Merge01Part0000.source,
    Block316Merge00Part0000.source,
    BlockSource316Rows000Count001.source,
    BlockSource316Rows001Count001.source,
    Block316Merge00Part0001.source,
    BlockSource316Rows002Count001.source,
    BlockSource316Rows003Count001.source,
    Block316Merge01Part0001.source,
    Block316Merge00Part0002.source,
    BlockSource316Rows004Count001.source,
    BlockSource316Rows005Count001.source,
    Block316Merge00Part0003.source,
    BlockSource316Rows006Count001.source,
    BlockSource316Rows007Count001.source,
    Block316Merge02Part0001.source,
    Block316Merge01Part0002.source,
    Block316Merge00Part0004.source,
    BlockSource316Rows008Count001.source,
    BlockSource316Rows009Count001.source,
    Block316Merge00Part0005.source,
    BlockSource316Rows010Count001.source,
    BlockSource316Rows011Count001.source,
    Block316Merge01Part0003.source,
    Block316Merge00Part0006.source,
    BlockSource316Rows012Count001.source,
    BlockSource316Rows013Count001.source,
    Block316Merge00Part0007.source,
    BlockSource316Rows014Count001.source,
    BlockSource316Rows015Count001.source]

private theorem sourceBlock316Merge03Part0001 :
    termSlice 16 16 (by decide) = Block316Merge03Part0001.source := by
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
    Block316Merge03Part0001.source,
    Block316Merge02Part0002.source,
    Block316Merge01Part0004.source,
    Block316Merge00Part0008.source,
    BlockSource316Rows016Count001.source,
    BlockSource316Rows017Count001.source,
    Block316Merge00Part0009.source,
    BlockSource316Rows018Count001.source,
    BlockSource316Rows019Count001.source,
    Block316Merge01Part0005.source,
    Block316Merge00Part0010.source,
    BlockSource316Rows020Count001.source,
    BlockSource316Rows021Count001.source,
    Block316Merge00Part0011.source,
    BlockSource316Rows022Count001.source,
    BlockSource316Rows023Count001.source,
    Block316Merge02Part0003.source,
    Block316Merge01Part0006.source,
    Block316Merge00Part0012.source,
    BlockSource316Rows024Count001.source,
    BlockSource316Rows025Count001.source,
    Block316Merge00Part0013.source,
    BlockSource316Rows026Count001.source,
    BlockSource316Rows027Count001.source,
    Block316Merge01Part0007.source,
    Block316Merge00Part0014.source,
    BlockSource316Rows028Count001.source,
    BlockSource316Rows029Count001.source,
    Block316Merge00Part0015.source,
    BlockSource316Rows030Count001.source,
    BlockSource316Rows031Count001.source]

private theorem sourceBlock316Merge04Part0000 :
    termSlice 0 32 (by decide) = Block316Merge04Part0000.source := by
  rw [Block316Merge04Part0000.source,
    termSlice_append 0 16 16 (by decide),
    sourceBlock316Merge03Part0000, sourceBlock316Merge03Part0001]

private theorem sourceBlock316Merge03Part0002 :
    termSlice 32 16 (by decide) = Block316Merge03Part0002.source := by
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
    Block316Merge03Part0002.source,
    Block316Merge02Part0004.source,
    Block316Merge01Part0008.source,
    Block316Merge00Part0016.source,
    BlockSource316Rows032Count001.source,
    BlockSource316Rows033Count001.source,
    Block316Merge00Part0017.source,
    BlockSource316Rows034Count001.source,
    BlockSource316Rows035Count001.source,
    Block316Merge01Part0009.source,
    Block316Merge00Part0018.source,
    BlockSource316Rows036Count001.source,
    BlockSource316Rows037Count001.source,
    Block316Merge00Part0019.source,
    BlockSource316Rows038Count001.source,
    BlockSource316Rows039Count001.source,
    Block316Merge02Part0005.source,
    Block316Merge01Part0010.source,
    Block316Merge00Part0020.source,
    BlockSource316Rows040Count001.source,
    BlockSource316Rows041Count001.source,
    Block316Merge00Part0021.source,
    BlockSource316Rows042Count001.source,
    BlockSource316Rows043Count001.source,
    Block316Merge01Part0011.source,
    Block316Merge00Part0022.source,
    BlockSource316Rows044Count001.source,
    BlockSource316Rows045Count001.source,
    Block316Merge00Part0023.source,
    BlockSource316Rows046Count001.source,
    BlockSource316Rows047Count001.source]

private theorem sourceBlock316Merge03Part0003 :
    termSlice 48 16 (by decide) = Block316Merge03Part0003.source := by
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
    Block316Merge03Part0003.source,
    Block316Merge02Part0006.source,
    Block316Merge01Part0012.source,
    Block316Merge00Part0024.source,
    BlockSource316Rows048Count001.source,
    BlockSource316Rows049Count001.source,
    Block316Merge00Part0025.source,
    BlockSource316Rows050Count001.source,
    BlockSource316Rows051Count001.source,
    Block316Merge01Part0013.source,
    Block316Merge00Part0026.source,
    BlockSource316Rows052Count001.source,
    BlockSource316Rows053Count001.source,
    Block316Merge00Part0027.source,
    BlockSource316Rows054Count001.source,
    BlockSource316Rows055Count001.source,
    Block316Merge02Part0007.source,
    Block316Merge01Part0014.source,
    Block316Merge00Part0028.source,
    BlockSource316Rows056Count001.source,
    BlockSource316Rows057Count001.source,
    Block316Merge00Part0029.source,
    BlockSource316Rows058Count001.source,
    BlockSource316Rows059Count001.source,
    Block316Merge01Part0015.source,
    Block316Merge00Part0030.source,
    BlockSource316Rows060Count001.source,
    BlockSource316Rows061Count001.source,
    Block316Merge00Part0031.source,
    BlockSource316Rows062Count001.source,
    BlockSource316Rows063Count001.source]

private theorem sourceBlock316Merge04Part0001 :
    termSlice 32 32 (by decide) = Block316Merge04Part0001.source := by
  rw [Block316Merge04Part0001.source,
    termSlice_append 32 16 16 (by decide),
    sourceBlock316Merge03Part0002, sourceBlock316Merge03Part0003]

private theorem sourceBlock316Merge05Part0000 :
    termSlice 0 64 (by decide) = Block316Merge05Part0000.source := by
  rw [Block316Merge05Part0000.source,
    termSlice_append 0 32 32 (by decide),
    sourceBlock316Merge04Part0000, sourceBlock316Merge04Part0001]

private theorem sourceBlock316Merge03Part0004 :
    termSlice 64 16 (by decide) = Block316Merge03Part0004.source := by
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
    Block316Merge03Part0004.source,
    Block316Merge02Part0008.source,
    Block316Merge01Part0016.source,
    Block316Merge00Part0032.source,
    BlockSource316Rows064Count001.source,
    BlockSource316Rows065Count001.source,
    Block316Merge00Part0033.source,
    BlockSource316Rows066Count001.source,
    BlockSource316Rows067Count001.source,
    Block316Merge01Part0017.source,
    Block316Merge00Part0034.source,
    BlockSource316Rows068Count001.source,
    BlockSource316Rows069Count001.source,
    Block316Merge00Part0035.source,
    BlockSource316Rows070Count001.source,
    BlockSource316Rows071Count001.source,
    Block316Merge02Part0009.source,
    Block316Merge01Part0018.source,
    Block316Merge00Part0036.source,
    BlockSource316Rows072Count001.source,
    BlockSource316Rows073Count001.source,
    Block316Merge00Part0037.source,
    BlockSource316Rows074Count001.source,
    BlockSource316Rows075Count001.source,
    Block316Merge01Part0019.source,
    Block316Merge00Part0038.source,
    BlockSource316Rows076Count001.source,
    BlockSource316Rows077Count001.source,
    Block316Merge00Part0039.source,
    BlockSource316Rows078Count001.source,
    BlockSource316Rows079Count001.source]

private theorem sourceBlock316Merge03Part0005 :
    termSlice 80 16 (by decide) = Block316Merge03Part0005.source := by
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
    Block316Merge03Part0005.source,
    Block316Merge02Part0010.source,
    Block316Merge01Part0020.source,
    Block316Merge00Part0040.source,
    BlockSource316Rows080Count001.source,
    BlockSource316Rows081Count001.source,
    Block316Merge00Part0041.source,
    BlockSource316Rows082Count001.source,
    BlockSource316Rows083Count001.source,
    Block316Merge01Part0021.source,
    Block316Merge00Part0042.source,
    BlockSource316Rows084Count001.source,
    BlockSource316Rows085Count001.source,
    Block316Merge00Part0043.source,
    BlockSource316Rows086Count001.source,
    BlockSource316Rows087Count001.source,
    Block316Merge02Part0011.source,
    Block316Merge01Part0022.source,
    Block316Merge00Part0044.source,
    BlockSource316Rows088Count001.source,
    BlockSource316Rows089Count001.source,
    Block316Merge00Part0045.source,
    BlockSource316Rows090Count001.source,
    BlockSource316Rows091Count001.source,
    Block316Merge01Part0023.source,
    Block316Merge00Part0046.source,
    BlockSource316Rows092Count001.source,
    BlockSource316Rows093Count001.source,
    Block316Merge00Part0047.source,
    BlockSource316Rows094Count001.source,
    BlockSource316Rows095Count001.source]

private theorem sourceBlock316Merge04Part0002 :
    termSlice 64 32 (by decide) = Block316Merge04Part0002.source := by
  rw [Block316Merge04Part0002.source,
    termSlice_append 64 16 16 (by decide),
    sourceBlock316Merge03Part0004, sourceBlock316Merge03Part0005]

private theorem sourceBlock316Merge03Part0006 :
    termSlice 96 16 (by decide) = Block316Merge03Part0006.source := by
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
    Block316Merge03Part0006.source,
    Block316Merge02Part0012.source,
    Block316Merge01Part0024.source,
    Block316Merge00Part0048.source,
    BlockSource316Rows096Count001.source,
    BlockSource316Rows097Count001.source,
    Block316Merge00Part0049.source,
    BlockSource316Rows098Count001.source,
    BlockSource316Rows099Count001.source,
    Block316Merge01Part0025.source,
    Block316Merge00Part0050.source,
    BlockSource316Rows100Count001.source,
    BlockSource316Rows101Count001.source,
    Block316Merge00Part0051.source,
    BlockSource316Rows102Count001.source,
    BlockSource316Rows103Count001.source,
    Block316Merge02Part0013.source,
    Block316Merge01Part0026.source,
    Block316Merge00Part0052.source,
    BlockSource316Rows104Count001.source,
    BlockSource316Rows105Count001.source,
    Block316Merge00Part0053.source,
    BlockSource316Rows106Count001.source,
    BlockSource316Rows107Count001.source,
    Block316Merge01Part0027.source,
    Block316Merge00Part0054.source,
    BlockSource316Rows108Count001.source,
    BlockSource316Rows109Count001.source,
    Block316Merge00Part0055.source,
    BlockSource316Rows110Count001.source,
    BlockSource316Rows111Count001.source]

private theorem sourceBlock316Merge03Part0007 :
    termSlice 112 16 (by decide) = Block316Merge03Part0007.source := by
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
    Block316Merge03Part0007.source,
    Block316Merge02Part0014.source,
    Block316Merge01Part0028.source,
    Block316Merge00Part0056.source,
    BlockSource316Rows112Count001.source,
    BlockSource316Rows113Count001.source,
    Block316Merge00Part0057.source,
    BlockSource316Rows114Count001.source,
    BlockSource316Rows115Count001.source,
    Block316Merge01Part0029.source,
    Block316Merge00Part0058.source,
    BlockSource316Rows116Count001.source,
    BlockSource316Rows117Count001.source,
    Block316Merge00Part0059.source,
    BlockSource316Rows118Count001.source,
    BlockSource316Rows119Count001.source,
    Block316Merge02Part0015.source,
    Block316Merge01Part0030.source,
    Block316Merge00Part0060.source,
    BlockSource316Rows120Count001.source,
    BlockSource316Rows121Count001.source,
    Block316Merge00Part0061.source,
    BlockSource316Rows122Count001.source,
    BlockSource316Rows123Count001.source,
    Block316Merge01Part0031.source,
    Block316Merge00Part0062.source,
    BlockSource316Rows124Count001.source,
    BlockSource316Rows125Count001.source,
    Block316Merge00Part0063.source,
    BlockSource316Rows126Count001.source,
    BlockSource316Rows127Count001.source]

private theorem sourceBlock316Merge04Part0003 :
    termSlice 96 32 (by decide) = Block316Merge04Part0003.source := by
  rw [Block316Merge04Part0003.source,
    termSlice_append 96 16 16 (by decide),
    sourceBlock316Merge03Part0006, sourceBlock316Merge03Part0007]

private theorem sourceBlock316Merge05Part0001 :
    termSlice 64 64 (by decide) = Block316Merge05Part0001.source := by
  rw [Block316Merge05Part0001.source,
    termSlice_append 64 32 32 (by decide),
    sourceBlock316Merge04Part0002, sourceBlock316Merge04Part0003]

private theorem sourceBlock316Merge06Part0000 :
    termSlice 0 128 (by decide) = Block316Merge06Part0000.source := by
  rw [Block316Merge06Part0000.source,
    termSlice_append 0 64 64 (by decide),
    sourceBlock316Merge05Part0000, sourceBlock316Merge05Part0001]

private theorem sourceBlock316Merge03Part0008 :
    termSlice 128 16 (by decide) = Block316Merge03Part0008.source := by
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
    Block316Merge03Part0008.source,
    Block316Merge02Part0016.source,
    Block316Merge01Part0032.source,
    Block316Merge00Part0064.source,
    BlockSource316Rows128Count001.source,
    BlockSource316Rows129Count001.source,
    Block316Merge00Part0065.source,
    BlockSource316Rows130Count001.source,
    BlockSource316Rows131Count001.source,
    Block316Merge01Part0033.source,
    Block316Merge00Part0066.source,
    BlockSource316Rows132Count001.source,
    BlockSource316Rows133Count001.source,
    Block316Merge00Part0067.source,
    BlockSource316Rows134Count001.source,
    BlockSource316Rows135Count001.source,
    Block316Merge02Part0017.source,
    Block316Merge01Part0034.source,
    Block316Merge00Part0068.source,
    BlockSource316Rows136Count001.source,
    BlockSource316Rows137Count001.source,
    Block316Merge00Part0069.source,
    BlockSource316Rows138Count001.source,
    BlockSource316Rows139Count001.source,
    Block316Merge01Part0035.source,
    Block316Merge00Part0070.source,
    BlockSource316Rows140Count001.source,
    BlockSource316Rows141Count001.source,
    Block316Merge00Part0071.source,
    BlockSource316Rows142Count001.source,
    BlockSource316Rows143Count001.source]

private theorem sourceBlock316Merge03Part0009 :
    termSlice 144 16 (by decide) = Block316Merge03Part0009.source := by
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
    Block316Merge03Part0009.source,
    Block316Merge02Part0018.source,
    Block316Merge01Part0036.source,
    Block316Merge00Part0072.source,
    BlockSource316Rows144Count001.source,
    BlockSource316Rows145Count001.source,
    Block316Merge00Part0073.source,
    BlockSource316Rows146Count001.source,
    BlockSource316Rows147Count001.source,
    Block316Merge01Part0037.source,
    Block316Merge00Part0074.source,
    BlockSource316Rows148Count001.source,
    BlockSource316Rows149Count001.source,
    Block316Merge00Part0075.source,
    BlockSource316Rows150Count001.source,
    BlockSource316Rows151Count001.source,
    Block316Merge02Part0019.source,
    Block316Merge01Part0038.source,
    Block316Merge00Part0076.source,
    BlockSource316Rows152Count001.source,
    BlockSource316Rows153Count001.source,
    Block316Merge00Part0077.source,
    BlockSource316Rows154Count001.source,
    BlockSource316Rows155Count001.source,
    Block316Merge01Part0039.source,
    Block316Merge00Part0078.source,
    BlockSource316Rows156Count001.source,
    BlockSource316Rows157Count001.source,
    Block316Merge00Part0079.source,
    BlockSource316Rows158Count001.source,
    BlockSource316Rows159Count001.source]

private theorem sourceBlock316Merge04Part0004 :
    termSlice 128 32 (by decide) = Block316Merge04Part0004.source := by
  rw [Block316Merge04Part0004.source,
    termSlice_append 128 16 16 (by decide),
    sourceBlock316Merge03Part0008, sourceBlock316Merge03Part0009]

private theorem sourceBlock316Merge03Part0010 :
    termSlice 160 16 (by decide) = Block316Merge03Part0010.source := by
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
    Block316Merge03Part0010.source,
    Block316Merge02Part0020.source,
    Block316Merge01Part0040.source,
    Block316Merge00Part0080.source,
    BlockSource316Rows160Count001.source,
    BlockSource316Rows161Count001.source,
    Block316Merge00Part0081.source,
    BlockSource316Rows162Count001.source,
    BlockSource316Rows163Count001.source,
    Block316Merge01Part0041.source,
    Block316Merge00Part0082.source,
    BlockSource316Rows164Count001.source,
    BlockSource316Rows165Count001.source,
    Block316Merge00Part0083.source,
    BlockSource316Rows166Count001.source,
    BlockSource316Rows167Count001.source,
    Block316Merge02Part0021.source,
    Block316Merge01Part0042.source,
    Block316Merge00Part0084.source,
    BlockSource316Rows168Count001.source,
    BlockSource316Rows169Count001.source,
    Block316Merge00Part0085.source,
    BlockSource316Rows170Count001.source,
    BlockSource316Rows171Count001.source,
    Block316Merge01Part0043.source,
    Block316Merge00Part0086.source,
    BlockSource316Rows172Count001.source,
    BlockSource316Rows173Count001.source,
    Block316Merge00Part0087.source,
    BlockSource316Rows174Count001.source,
    BlockSource316Rows175Count001.source]

private theorem sourceBlock316Merge03Part0011 :
    termSlice 176 16 (by decide) = Block316Merge03Part0011.source := by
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
    Block316Merge03Part0011.source,
    Block316Merge02Part0022.source,
    Block316Merge01Part0044.source,
    Block316Merge00Part0088.source,
    BlockSource316Rows176Count001.source,
    BlockSource316Rows177Count001.source,
    Block316Merge00Part0089.source,
    BlockSource316Rows178Count001.source,
    BlockSource316Rows179Count001.source,
    Block316Merge01Part0045.source,
    Block316Merge00Part0090.source,
    BlockSource316Rows180Count001.source,
    BlockSource316Rows181Count001.source,
    Block316Merge00Part0091.source,
    BlockSource316Rows182Count001.source,
    BlockSource316Rows183Count001.source,
    Block316Merge02Part0023.source,
    Block316Merge01Part0046.source,
    Block316Merge00Part0092.source,
    BlockSource316Rows184Count001.source,
    BlockSource316Rows185Count001.source,
    Block316Merge00Part0093.source,
    BlockSource316Rows186Count001.source,
    BlockSource316Rows187Count001.source,
    Block316Merge01Part0047.source,
    Block316Merge00Part0094.source,
    BlockSource316Rows188Count001.source,
    BlockSource316Rows189Count001.source,
    Block316Merge00Part0095.source,
    BlockSource316Rows190Count001.source,
    BlockSource316Rows191Count001.source]

private theorem sourceBlock316Merge04Part0005 :
    termSlice 160 32 (by decide) = Block316Merge04Part0005.source := by
  rw [Block316Merge04Part0005.source,
    termSlice_append 160 16 16 (by decide),
    sourceBlock316Merge03Part0010, sourceBlock316Merge03Part0011]

private theorem sourceBlock316Merge05Part0002 :
    termSlice 128 64 (by decide) = Block316Merge05Part0002.source := by
  rw [Block316Merge05Part0002.source,
    termSlice_append 128 32 32 (by decide),
    sourceBlock316Merge04Part0004, sourceBlock316Merge04Part0005]

private theorem sourceBlock316Merge03Part0012 :
    termSlice 192 16 (by decide) = Block316Merge03Part0012.source := by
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
    Block316Merge03Part0012.source,
    Block316Merge02Part0024.source,
    Block316Merge01Part0048.source,
    Block316Merge00Part0096.source,
    BlockSource316Rows192Count001.source,
    BlockSource316Rows193Count001.source,
    Block316Merge00Part0097.source,
    BlockSource316Rows194Count001.source,
    BlockSource316Rows195Count001.source,
    Block316Merge01Part0049.source,
    Block316Merge00Part0098.source,
    BlockSource316Rows196Count001.source,
    BlockSource316Rows197Count001.source,
    Block316Merge00Part0099.source,
    BlockSource316Rows198Count001.source,
    BlockSource316Rows199Count001.source,
    Block316Merge02Part0025.source,
    Block316Merge01Part0050.source,
    Block316Merge00Part0100.source,
    BlockSource316Rows200Count001.source,
    BlockSource316Rows201Count001.source,
    Block316Merge00Part0101.source,
    BlockSource316Rows202Count001.source,
    BlockSource316Rows203Count001.source,
    Block316Merge01Part0051.source,
    Block316Merge00Part0102.source,
    BlockSource316Rows204Count001.source,
    BlockSource316Rows205Count001.source,
    Block316Merge00Part0103.source,
    BlockSource316Rows206Count001.source,
    BlockSource316Rows207Count001.source]

private theorem sourceBlock316Merge03Part0013 :
    termSlice 208 16 (by decide) = Block316Merge03Part0013.source := by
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
    Block316Merge03Part0013.source,
    Block316Merge02Part0026.source,
    Block316Merge01Part0052.source,
    Block316Merge00Part0104.source,
    BlockSource316Rows208Count001.source,
    BlockSource316Rows209Count001.source,
    Block316Merge00Part0105.source,
    BlockSource316Rows210Count001.source,
    BlockSource316Rows211Count001.source,
    Block316Merge01Part0053.source,
    Block316Merge00Part0106.source,
    BlockSource316Rows212Count001.source,
    BlockSource316Rows213Count001.source,
    Block316Merge00Part0107.source,
    BlockSource316Rows214Count001.source,
    BlockSource316Rows215Count001.source,
    Block316Merge02Part0027.source,
    Block316Merge01Part0054.source,
    Block316Merge00Part0108.source,
    BlockSource316Rows216Count001.source,
    BlockSource316Rows217Count001.source,
    Block316Merge00Part0109.source,
    BlockSource316Rows218Count001.source,
    BlockSource316Rows219Count001.source,
    Block316Merge01Part0055.source,
    Block316Merge00Part0110.source,
    BlockSource316Rows220Count001.source,
    BlockSource316Rows221Count001.source,
    Block316Merge00Part0111.source,
    BlockSource316Rows222Count001.source,
    BlockSource316Rows223Count001.source]

private theorem sourceBlock316Merge04Part0006 :
    termSlice 192 32 (by decide) = Block316Merge04Part0006.source := by
  rw [Block316Merge04Part0006.source,
    termSlice_append 192 16 16 (by decide),
    sourceBlock316Merge03Part0012, sourceBlock316Merge03Part0013]

private theorem sourceBlock316Merge03Part0014 :
    termSlice 224 16 (by decide) = Block316Merge03Part0014.source := by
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
    Block316Merge03Part0014.source,
    Block316Merge02Part0028.source,
    Block316Merge01Part0056.source,
    Block316Merge00Part0112.source,
    BlockSource316Rows224Count001.source,
    BlockSource316Rows225Count001.source,
    Block316Merge00Part0113.source,
    BlockSource316Rows226Count001.source,
    BlockSource316Rows227Count001.source,
    Block316Merge01Part0057.source,
    Block316Merge00Part0114.source,
    BlockSource316Rows228Count001.source,
    BlockSource316Rows229Count001.source,
    Block316Merge00Part0115.source,
    BlockSource316Rows230Count001.source,
    BlockSource316Rows231Count001.source,
    Block316Merge02Part0029.source,
    Block316Merge01Part0058.source,
    Block316Merge00Part0116.source,
    BlockSource316Rows232Count001.source,
    BlockSource316Rows233Count001.source,
    Block316Merge00Part0117.source,
    BlockSource316Rows234Count001.source,
    BlockSource316Rows235Count001.source,
    Block316Merge01Part0059.source,
    Block316Merge00Part0118.source,
    BlockSource316Rows236Count001.source,
    BlockSource316Rows237Count001.source,
    Block316Merge00Part0119.source,
    BlockSource316Rows238Count001.source,
    BlockSource316Rows239Count001.source]

private theorem sourceBlock316Merge03Part0015 :
    termSlice 240 16 (by decide) = Block316Merge03Part0015.source := by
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
    Block316Merge03Part0015.source,
    Block316Merge02Part0030.source,
    Block316Merge01Part0060.source,
    Block316Merge00Part0120.source,
    BlockSource316Rows240Count001.source,
    BlockSource316Rows241Count001.source,
    Block316Merge00Part0121.source,
    BlockSource316Rows242Count001.source,
    BlockSource316Rows243Count001.source,
    Block316Merge01Part0061.source,
    Block316Merge00Part0122.source,
    BlockSource316Rows244Count001.source,
    BlockSource316Rows245Count001.source,
    Block316Merge00Part0123.source,
    BlockSource316Rows246Count001.source,
    BlockSource316Rows247Count001.source,
    Block316Merge02Part0031.source,
    Block316Merge01Part0062.source,
    Block316Merge00Part0124.source,
    BlockSource316Rows248Count001.source,
    BlockSource316Rows249Count001.source,
    Block316Merge00Part0125.source,
    BlockSource316Rows250Count001.source,
    BlockSource316Rows251Count001.source,
    Block316Merge01Part0063.source,
    Block316Merge00Part0126.source,
    BlockSource316Rows252Count001.source,
    BlockSource316Rows253Count001.source,
    Block316Merge00Part0127.source,
    BlockSource316Rows254Count001.source,
    BlockSource316Rows255Count001.source]

private theorem sourceBlock316Merge04Part0007 :
    termSlice 224 32 (by decide) = Block316Merge04Part0007.source := by
  rw [Block316Merge04Part0007.source,
    termSlice_append 224 16 16 (by decide),
    sourceBlock316Merge03Part0014, sourceBlock316Merge03Part0015]

private theorem sourceBlock316Merge05Part0003 :
    termSlice 192 64 (by decide) = Block316Merge05Part0003.source := by
  rw [Block316Merge05Part0003.source,
    termSlice_append 192 32 32 (by decide),
    sourceBlock316Merge04Part0006, sourceBlock316Merge04Part0007]

private theorem sourceBlock316Merge06Part0001 :
    termSlice 128 128 (by decide) = Block316Merge06Part0001.source := by
  rw [Block316Merge06Part0001.source,
    termSlice_append 128 64 64 (by decide),
    sourceBlock316Merge05Part0002, sourceBlock316Merge05Part0003]

private theorem sourceBlock316Merge07Part0000 :
    termSlice 0 256 (by decide) = Block316Merge07Part0000.source := by
  rw [Block316Merge07Part0000.source,
    termSlice_append 0 128 128 (by decide),
    sourceBlock316Merge06Part0000, sourceBlock316Merge06Part0001]

private theorem sourceBlock316Merge03Part0016 :
    termSlice 256 9 (by decide) = Block316Merge03Part0016.source := by
  rw [termSlice_append 256 1 8 (by decide),
    termSlice_append 257 1 7 (by decide),
    termSlice_append 258 1 6 (by decide),
    termSlice_append 259 1 5 (by decide),
    termSlice_append 260 1 4 (by decide),
    termSlice_append 261 1 3 (by decide),
    termSlice_append 262 1 2 (by decide),
    termSlice_append 263 1 1 (by decide)]
  simp only [List.append_assoc,
    Block316Merge03Part0016.source,
    Block316Merge02Part0032.source,
    Block316Merge01Part0064.source,
    Block316Merge00Part0128.source,
    BlockSource316Rows256Count001.source,
    BlockSource316Rows257Count001.source,
    Block316Merge00Part0129.source,
    BlockSource316Rows258Count001.source,
    BlockSource316Rows259Count001.source,
    Block316Merge01Part0065.source,
    Block316Merge00Part0130.source,
    BlockSource316Rows260Count001.source,
    BlockSource316Rows261Count001.source,
    Block316Merge00Part0131.source,
    BlockSource316Rows262Count001.source,
    BlockSource316Rows263Count001.source,
    BlockSource316Rows264Count001.source]

private theorem sourceBlock316Merge08Part0000 :
    termSlice 0 265 (by decide) = Block316Merge08Part0000.source := by
  rw [Block316Merge08Part0000.source,
    termSlice_append 0 256 9 (by decide),
    sourceBlock316Merge07Part0000, sourceBlock316Merge03Part0016]

theorem source_eq : source = EN.Certificate.ReplayResidualRows.Block316Merge08Part0000.source := by
  unfold source
  rw [← termSlice_full]
  exact sourceBlock316Merge08Part0000

theorem checked : ReplayCoefficientsEq source rows := by
  rw [source_eq]
  exact EN.Certificate.ReplayResidualRows.Block316Merge08Part0000.checked

theorem keysMatch : ReplaySameKeys source rows := by
  rw [source_eq]
  exact EN.Certificate.ReplayResidualRows.Block316Merge08Part0000.keysMatch

end EN.Certificate.ReplayResidualRows.BlockSource316
end
