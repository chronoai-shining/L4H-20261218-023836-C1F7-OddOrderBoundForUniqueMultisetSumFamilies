import OrbitStage4
import OrbitStage5
import OrbitStage6
import OrbitStage7
import RankThreeNormalization
import PrefixRestriction

namespace GenkinRankThree

private theorem mem_getD {α : Type*} {l : List α} {a fallback : α} (h : a ∈ l) :
    ∃ j : Fin l.length, l.getD j.val fallback = a := by
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp h
  refine ⟨j, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt, Option.getD_some]
  exact hj

private theorem peel {k n : ℕ} {codes : List ℕ} (h : Extendable (k + 1) n (label n codes)) :
    ∃ x : Fin 343, Extendable k (n + 1) (extension n codes x) := by
  obtain ⟨v, more⟩ := h
  refine ⟨encodePoint v, ?_⟩
  unfold extension
  rw [decode_encode]
  exact more

/-- No eight-entry UMS family extends the standard affine basis. -/
theorem normalized_no_eight : ¬ Extendable 4 4 (label 4 [0, 1, 7, 49]) := by
  intro added
  obtain ⟨x5, plus5⟩ := peel added
  obtain ⟨r5, mem5, next5⟩ := stage4 0 x5 3 plus5
  obtain ⟨j5, hj5⟩ := mem_getD (fallback := []) mem5
  obtain ⟨x6, plus6⟩ := peel next5
  rw [← hj5] at plus6
  obtain ⟨r6, mem6, next6⟩ := stage5 j5 x6 2 plus6
  obtain ⟨j6, hj6⟩ := mem_getD (fallback := []) mem6
  obtain ⟨x7, plus7⟩ := peel next6
  rw [← hj6] at plus7
  obtain ⟨r7, mem7, next7⟩ := stage6 j6 x7 1 plus7
  obtain ⟨j7, hj7⟩ := mem_getD (fallback := []) mem7
  obtain ⟨x8, plus8⟩ := peel next7
  rw [← hj7] at plus8
  obtain ⟨r8, mem8, _⟩ := stage7 j7 x8 0 plus8
  exact List.not_mem_nil mem8

/-- Every UMS family over the elementary abelian group of order 343 has at most seven labels. -/
theorem family_card_le_seven {n : ℕ} (a : Fin n → V) (good : GenkinExtension.UMS a) : n ≤ 7 := by
  by_contra! excess
  have bound : 8 ≤ n := by omega
  exact normalized_no_eight
    (normalized_extension_of_eight _ (ums_of_prefix bound a good))

/-- Specialization of Genkin's odd-order bound to the elementary abelian rank-three group. -/
theorem odd_order_bound {n : ℕ} (a : Fin n → V) (good : GenkinExtension.UMS a) :
    2 ^ n - 1 ≤ Fintype.card V := by
  have h := family_card_le_seven a good
  have exponents : (2 : ℕ)^n ≤ 2^7 := Nat.pow_le_pow_right (by decide) h
  have card : Fintype.card V = 343 := by
    simp [V, Fintype.card_prod, ZMod.card]
  rw [card]
  norm_num at exponents
  omega

end GenkinRankThree

#print axioms GenkinRankThree.normalized_no_eight

#print axioms GenkinRankThree.family_card_le_seven
#print axioms GenkinRankThree.odd_order_bound
