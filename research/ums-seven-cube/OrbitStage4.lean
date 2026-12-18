import OrbitRepresentatives

namespace GenkinRankThree

open GenkinExtension

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def table0 : Array OrbitWitness := #[
  .collision 135440, .collision 135425, .collision 4400, .transport 0 205840 0 1 7 49, .collision 200960, .transport 0 205120 0 5 7 49,
  .collision 4355, .collision 135185, .collision 4640, .transport 1 213520 0 1 7 49, .transport 1 196930 7 3 43 91, .transport 1 200770 7 4 42 91,
  .transport 1 205840 0 1 12 49, .collision 135200, .collision 4880, .transport 1 213280 0 7 1 49, .transport 2 213520 0 1 7 49, .transport 2 205060 17 39 40 88,
  .transport 2 213505 1 6 13 55, .transport 1 213025 1 13 6 55, .collision 4865, .transport 0 201760 0 7 1 49, .transport 1 197185 1 21 13 55, .transport 2 201220 23 33 40 82,
  .transport 2 197140 24 33 39 81, .transport 1 201280 0 25 7 49, .transport 0 197665 1 13 6 55, .collision 5120, .collision 200720, .transport 1 204865 1 28 6 55,
  .transport 2 213250 7 42 43 91, .transport 1 205120 0 31 1 49, .collision 200705, .transport 2 205825 1 6 32 55, .transport 2 205840 0 1 34 49, .transport 0 201280 0 35 1 49,
  .transport 1 201760 0 7 36 49, .transport 1 197665 1 13 36 55, .transport 0 197185 1 37 6 55, .transport 2 201730 7 42 32 91, .collision 266240, .transport 2 197650 7 43 34 91,
  .collision 4115, .collision 135680, .collision 4145, .collision 4160, .transport 2 201760 0 7 46 49, .transport 2 197665 1 13 46 55,
  .collision 4100, .collision 131345, .collision 8480, .transport 1 148240 0 1 49 7, .transport 1 131395 49 3 295 301, .transport 1 135235 49 4 294 301,
  .transport 1 144400 0 1 54 7, .collision 131360, .collision 8720, .collision 131075, .transport 3 274960 0 1 7 49, .transport 4 274960 0 1 7 49,
  .transport 3 274945 1 6 13 55, .collision 131120, .collision 8705, .transport 1 82720 0 7 49 1, .transport 3 274720 0 7 1 49, .transport 5 274960 0 1 7 49,
  .transport 5 274945 1 6 13 55, .transport 3 274465 1 13 6 55, .transport 1 17185 1 13 55 6, .collision 8960, .transport 1 66115 49 21 301 295, .transport 4 274720 0 7 1 49,
  .transport 5 274690 7 42 43 91, .transport 4 274465 1 13 6 55, .transport 1 4675 49 25 301 294, .transport 3 213010 7 43 42 68, .transport 3 213250 7 42 43 69, .transport 1 73795 49 28 294 295,
  .transport 3 274690 7 42 43 91, .transport 3 274450 7 43 42 91, .transport 1 8515 49 31 295 294, .transport 4 213025 1 13 6 80, .transport 5 213250 7 42 43 75, .transport 4 213280 0 7 1 83,
  .transport 1 78880 0 7 84 1, .collision 131840, .transport 1 13345 1 13 85 6, .transport 3 213025 1 13 6 86, .transport 5 213505 1 6 13 87, .transport 5 213520 0 1 7 89,
  .transport 3 213280 0 7 1 90, .collision 131600, .collision 131585, .collision 8240, .transport 3 213505 1 6 13 93, .transport 4 213520 0 1 7 95,
  .transport 3 213520 0 1 7 96, .collision 8195, .collision 12560, .transport 1 147760 0 49 1 7, .transport 2 148240 0 1 49 7, .transport 2 143620 101 249 250 256,
  .transport 2 148225 1 6 55 13, .transport 1 147505 1 55 6 13, .collision 12545, .transport 1 82480 0 49 7 1, .transport 3 270640 0 49 1 7, .transport 5 271120 0 1 49 7,
  .transport 5 271105 1 6 55 13, .transport 3 270385 1 55 6 13, .transport 1 16945 1 55 13 6, .collision 12800, .transport 2 82720 0 7 49 1, .transport 5 267040 0 7 49 1,
  .collision 327680, .transport 5 262945 1 13 55 6, .transport 2 17185 1 13 55 6, .transport 4 78400 0 117 7 49, .transport 4 12865 1 117 13 55, .transport 2 78340 119 273 280 274,
  .transport 5 267010 7 42 91 43, .transport 5 262930 7 43 91 42, .transport 2 12820 122 278 284 277, .transport 5 74755 49 294 74 301, .transport 3 200740 124 282 275 276, .transport 5 9235 49 295 76 301,
  .transport 2 82690 7 42 91 43, .transport 3 266290 7 91 42 43, .transport 2 17170 7 43 91 42, .transport 5 136195 49 294 80 295, .transport 5 12820 130 270 276 318, .transport 5 78340 131 268 275 317,
  .transport 5 132115 49 295 83 294, .transport 1 81970 7 91 42 43, .transport 1 16690 7 91 43 42, .transport 4 143680 0 135 1 49, .transport 3 204820 136 264 263 270, .transport 5 143620 137 262 263 311,
  .transport 3 205060 138 261 262 268, .transport 4 143425 1 138 6 55, .collision 12305, .collision 12320, .transport 4 12610 7 135 43 91, .transport 5 5155 49 301 94 295,
  .transport 5 66595 49 301 95 294, .transport 4 77890 7 138 42 91, .collision 12290, .transport 0 136240 0 49 1 7, .transport 1 131905 1 147 55 13, .transport 2 135940 149 201 250 208,
  .transport 2 131860 150 201 249 207, .transport 1 136000 0 151 49 7, .transport 0 132145 1 55 6 13, .collision 16640, .transport 1 66370 7 147 91 43, .transport 4 270640 0 49 1 7,
  .transport 5 270595 49 294 295 301, .transport 4 270385 1 55 6 13, .transport 1 4930 7 151 91 42, .transport 3 147475 49 295 294 110, .transport 3 147715 49 294 295 111, .transport 2 74500 161 231 280 232,
  .transport 5 266755 49 294 301 295, .transport 5 262675 49 295 301 294, .transport 2 8980 164 236 284 235, .transport 5 78850 7 42 158 91, .transport 3 135220 166 282 233 234, .transport 5 13330 7 43 160 91,
  .transport 2 66340 168 231 273 225, .transport 4 266290 7 91 42 43, .transport 2 4900 170 236 278 229, .transport 6 274960 0 1 7 49, .transport 3 78400 0 172 7 49, .transport 3 12865 1 172 13 55,
  .transport 6 274945 1 6 13 55, .transport 1 74560 0 175 49 1, .transport 1 9025 1 175 55 6, .transport 5 144385 1 6 176 55, .transport 3 143680 0 178 1 49, .collision 204800,
  .transport 3 143425 1 179 6 55, .transport 5 144400 0 1 181 49, .transport 0 66610 7 91 42 43, .transport 3 81955 49 301 294 134, .transport 3 73780 184 264 215 222, .transport 3 12610 7 178 43 91,
  .transport 3 77890 7 179 42 91, .transport 3 8500 187 261 213 219, .transport 3 16675 49 301 295 139, .collision 16400, .transport 3 82435 49 294 301 141, .transport 5 13345 1 13 190 55,
  .transport 6 274690 7 42 43 91, .transport 5 78880 0 7 193 49, .transport 3 16915 49 295 301 145, .collision 16385, .collision 196880, .transport 1 143425 1 196 6 13,
  .transport 2 147715 49 294 295 301, .transport 1 143680 0 199 1 7, .collision 196865, .transport 2 144385 1 6 200 13, .transport 2 144400 0 1 202 7, .transport 1 77890 7 196 42 43,
  .transport 3 270595 49 294 295 301, .transport 3 270355 49 295 294 301, .transport 1 12610 7 199 43 42, .transport 4 147505 1 55 6 206, .transport 5 147715 49 294 295 159, .transport 4 147760 0 49 1 209,
  .transport 2 82435 49 294 301 295, .transport 3 266275 49 301 294 295, .transport 2 16915 49 295 301 294, .transport 5 201730 7 42 206 43, .transport 5 8980 214 186 234 192, .transport 5 74500 215 184 233 191,
  .transport 5 197650 7 43 209 42, .transport 1 78400 0 217 7 1, .transport 1 12865 1 217 13 6, .transport 5 205825 1 6 218 13, .transport 3 205120 0 220 1 7, .collision 197120,
  .transport 3 204865 1 221 6 13, .transport 5 205840 0 1 223 7, .collision 196625, .transport 4 81970 7 91 42 218, .transport 5 4900 226 180 222 174, .collision 196640,
  .collision 196610, .transport 5 66340 229 177 219 170, .transport 4 16690 7 91 43 223, .transport 2 78850 7 42 224 43, .transport 5 82435 49 294 301 183, .transport 5 135940 233 166 215 167,
  .transport 3 200770 7 227 42 43, .transport 5 131860 235 165 213 164, .transport 5 16915 49 295 301 187, .transport 2 13330 7 43 230 42, .transport 2 78880 0 7 238 1, .transport 4 82480 0 49 7 239,
  .transport 5 197665 1 13 239 6, .transport 5 201760 0 7 241 1, .transport 4 16945 1 55 13 241, .transport 2 13345 1 13 242 6, .collision 20480, .transport 0 136000 0 245 1 7,
  .transport 1 136240 0 49 246 7, .transport 1 132145 1 55 246 13, .transport 0 131905 1 247 6 13, .transport 2 136195 49 294 200 301, .collision 262400, .transport 2 132115 49 295 202 301,
  .transport 1 74800 0 49 252 1, .collision 143360, .transport 1 9265 1 55 253 6, .transport 3 147505 1 55 6 254, .transport 5 148225 1 6 55 255, .transport 5 148240 0 1 49 257,
  .transport 3 147760 0 49 1 258, .transport 1 66610 7 91 252 43, .transport 1 5170 7 91 253 42, .transport 4 205120 0 261 1 7, .transport 3 143380 262 138 137 186, .transport 5 205060 263 136 137 143,
  .transport 3 143620 264 135 136 184, .transport 4 204865 1 264 6 13, .transport 0 66370 7 259 42 43, .transport 3 81970 7 91 42 260, .transport 3 77860 268 138 131 180, .transport 3 8515 49 220 295 301,
  .transport 3 73795 49 221 294 301, .transport 3 12580 271 135 129 177, .transport 3 16690 7 91 43 265, .transport 2 74755 49 294 224 295, .transport 5 82690 7 42 91 267, .transport 5 201220 275 124 131 125,
  .transport 3 135235 49 227 294 295, .transport 5 197140 277 123 129 122, .transport 5 17170 7 43 91 271, .transport 2 9235 49 295 230 294, .collision 262160, .transport 5 82720 0 7 49 281,
  .transport 3 78340 282 117 124 166, .transport 3 12820 283 117 123 165, .transport 5 17185 1 13 55 283, .collision 262145, .transport 6 213250 7 42 43 279, .transport 2 66595 49 301 238 295,
  .transport 3 82480 0 49 7 288, .transport 4 200770 7 282 42 43, .transport 3 16945 1 55 13 289, .transport 2 5155 49 301 242 294, .transport 6 213505 1 6 13 291, .transport 6 213520 0 1 7 293,
  .collision 275, .collision 139520, .collision 305, .collision 320, .transport 2 136240 0 49 298 7, .transport 2 132145 1 55 298 13,
  .collision 260, .collision 139280, .collision 139265, .collision 560, .transport 3 148225 1 6 55 303, .transport 4 148240 0 1 49 305,
  .transport 3 148240 0 1 49 306, .collision 515, .collision 785, .collision 800, .transport 4 8515 49 261 295 301, .transport 5 5170 7 91 304 43,
  .transport 5 66610 7 91 305 42, .transport 4 73795 49 264 294 301, .collision 770, .collision 1040, .transport 3 82690 7 42 91 309, .transport 5 9265 1 55 316 13,
  .transport 6 270595 49 294 295 301, .transport 5 74800 0 49 319 7, .transport 3 17170 7 43 91 313, .collision 1025, .transport 2 74800 0 49 322 1, .transport 4 82720 0 7 49 323,
  .transport 5 132145 1 55 323 6, .transport 5 136240 0 49 325 1, .transport 4 17185 1 13 55 325, .transport 2 9265 1 55 326 6, .collision 1280, .transport 2 66610 7 91 322 43,
  .transport 3 82720 0 7 49 330, .transport 4 135235 49 282 294 295, .transport 3 17185 1 13 55 331, .transport 2 5170 7 91 326 42, .transport 6 148225 1 6 55 333, .transport 6 148240 0 1 49 335,
  .collision 20, .collision 35, .collision 50, .collision 65, .collision 80, .transport 6 82720 0 7 49 341,
  .collision 5]

private theorem replay0 : ∀ x : Fin 343,
    validate 4 (reps4.getD 0 []) x reps5
      (table0[x.val]?.getD (.collision 0)) = true := by
  decide +kernel

theorem stage4 (j : Fin 1) (x : Fin 343)
    (k : ℕ) (h : Extendable k 5 (extension 4 (reps4.getD j.val []) x)) :
    ∃ result ∈ reps5, Extendable k 5 (label 5 result) := by
  fin_cases j
  · exact validated_extension _ _ x _ _ (replay0 x) k h

end GenkinRankThree

#print axioms GenkinRankThree.stage4
