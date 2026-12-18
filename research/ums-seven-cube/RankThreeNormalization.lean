import OrbitCertificate

open GenkinExtension
open scoped BigOperators

namespace GenkinRankThree

/-- The anchored subset sums are injective for a family with unique multiset sums. -/
theorem anchored_sum_injective {G : Type*} [AddCommGroup G] {n : ℕ}
    (tail : Fin n → G) (good : UMS (Fin.cons (0 : G) tail)) :
    Function.Injective (fun s : Finset (Fin n) => ∑ i ∈ s, tail i) := by
  classical
  have oriented (s t : Finset (Fin n)) (ht : t.card ≤ s.card)
      (hEq : ∑ i ∈ s, tail i = ∑ i ∈ t, tail i) : s = t := by
    let si : Fin n → ℕ := fun i => if i ∈ s then 1 else 0
    let ti : Fin n → ℕ := fun i => if i ∈ t then 1 else 0
    let k : Fin n → ℕ := fun i => (if i ∈ s then 0 else 1) + ti i
    have balance (i : Fin n) : k i + si i = 1 + ti i := by
      by_cases h : i ∈ s <;> simp [k, si, h, add_comm]
    have hsi : (∑ i, si i) = s.card := by simp [si]
    have hti : (∑ i, ti i) = t.card := by simp [ti]
    have massTail : (∑ i, k i) + s.card = n + t.card := by
      have hh := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl
        (fun i _ => balance i)
      simpa [Finset.sum_add_distrib, hsi, hti] using hh
    have hsiTail : (∑ i, si i • tail i) = ∑ i ∈ s, tail i := by simp [si, ite_smul]
    have htiTail : (∑ i, ti i • tail i) = ∑ i ∈ t, tail i := by simp [ti, ite_smul]
    have valueTail : (∑ i, k i • tail i) = ∑ i, tail i := by
      have eq (i : Fin n) : k i • tail i + si i • tail i = tail i + ti i • tail i := by
        rw [← add_nsmul, balance, add_nsmul, one_nsmul]
      have hh := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl (fun i _ => eq i)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsiTail, htiTail, hEq] at hh
      exact add_right_cancel hh
    let vector : Fin (n + 1) → ℕ := Fin.cons (1 + (s.card - t.card)) k
    have mass : (∑ i, vector i) = n + 1 := by
      simp only [vector, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      omega
    have value : (∑ i, vector i • Fin.cons (0 : G) tail i) = ∑ i, Fin.cons (0 : G) tail i := by
      simp only [vector, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, nsmul_zero, zero_add]
      exact valueTail
    have eq := good vector mass value
    have kOne (i : Fin n) : k i = 1 := congrFun eq i.succ
    ext i
    have balanceAt := balance i
    rw [kOne i] at balanceAt
    by_cases h1 : i ∈ s <;> by_cases h2 : i ∈ t
    · exact iff_of_true h1 h2
    · simp [si, ti, h1, h2] at balanceAt
    · simp [si, ti, h1, h2] at balanceAt
    · exact iff_of_false h1 h2
  intro s t h
  rcases le_total t.card s.card with he | he
  · exact oriented s t he h
  · exact (oriented t s he h.symm).symm

/-- Any eight-label UMS family in rank three affinely spans the full space. -/
theorem anchored_span_top (points : Fin 8 → V) (good : UMS points) :
    Submodule.span (ZMod 7) (Set.range (fun i : Fin 7 => points i.succ - points 0)) = ⊤ := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let d : Fin 7 → V := fun i => points i.succ - points 0
  let S := Submodule.span (ZMod 7) (Set.range d)
  have translated : UMS (Fin.cons (0 : V) d) := by
    apply ums_of_map_add (AddMonoidHom.id V) (points 0)
    have eq : (fun i => points 0 + AddMonoidHom.id V (Fin.cons (α := fun _ => V) (0 : V) d i)) = points := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp [d]
    rwa [eq]
  have injection : Function.Injective (fun s : Finset (Fin 7) =>
      (⟨∑ i ∈ s, d i, Submodule.sum_mem S fun i _ => Submodule.subset_span ⟨i, rfl⟩⟩ : S)) := by
    intro s t h
    exact anchored_sum_injective d translated (congrArg Subtype.val h)
  have size := Nat.card_le_card_of_injective _ injection
  have sizeSets : Nat.card (Finset (Fin 7)) = 128 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_fin]
    decide
  have sizeField : Nat.card (ZMod 7) = 7 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [sizeSets, Module.natCard_eq_pow_finrank (K := ZMod 7), sizeField] at size
  have three : 3 ≤ Module.finrank (ZMod 7) S := by
    by_contra! h
    have small : Module.finrank (ZMod 7) S ≤ 2 := by omega
    have le : 7 ^ Module.finrank (ZMod 7) S ≤ 7 ^ 2 := Nat.pow_le_pow_right (by decide) small
    norm_num at le
    omega
  have rankV : Module.finrank (ZMod 7) V = 3 := by
    simp only [V, Module.finrank_prod, Module.finrank_self]
  change S = ⊤
  apply Submodule.eq_top_of_finrank_eq
  exact le_antisymm (Submodule.finrank_le S) (by simpa [rankV] using three)

private theorem prefix4_extendable (a : Fin 8 → V) (good : UMS a) :
    Extendable 4 4 (fun i => a (Fin.castLE (by decide : 4 ≤ 8) i)) := by
  refine ⟨a 4, a 5, a 6, a 7, ?_⟩
  change UMS (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
    (fun i : Fin 4 => a (Fin.castLE (by decide : 4 ≤ 8) i)) (a 4)) (a 5)) (a 6)) (a 7))
  convert good using 1
  funext i
  fin_cases i <;> rfl

private def coords (x : V) : Fin 3 → ZMod 7 := ![x.1, x.2.1, x.2.2]

theorem normalized_extension_of_eight (points : Fin 8 → V) (good : UMS points) :
    Extendable 4 4 (label 4 [0, 1, 7, 49]) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let d : Fin 7 → V := fun i => points i.succ - points 0
  obtain ⟨κ, a, inj, span, independent⟩ := exists_linearIndependent' (K := ZMod 7) d
  have : Finite κ := Finite.of_injective a inj
  let _ : Fintype κ := Fintype.ofFinite κ
  have size : Fintype.card κ = 3 := by
    rw [← finrank_span_eq_card independent, span]
    change Module.finrank (ZMod 7)
      (Submodule.span _ (Set.range fun i : Fin 7 => points i.succ - points 0)) = 3
    rw [anchored_span_top points good, finrank_top]
    simp [V, Module.finrank_prod]
  let E : Fin 3 ≃ κ := Fintype.equivOfCardEq (by simpa using size.symm)
  let index : Fin 3 → Fin 7 := a ∘ E
  let v : Fin 3 → V := d ∘ index
  have lin : LinearIndependent (ZMod 7) v := independent.comp E E.injective
  let f := affineLinear (v 0) (v 1) (v 2)
  have fInj : Function.Injective f := by
    intro x y same
    have h := map_sub f x y
    rw [same, sub_self] at h
    have sumZero : ∑ j : Fin 3, coords (x-y) j • v j = 0 := by
      simpa [f, affineLinear, coords, Fin.sum_univ_succ, add_assoc] using h
    have zero := (Fintype.linearIndependent_iff.mp lin) (coords (x-y)) sumZero
    apply sub_eq_zero.mp
    apply Prod.ext
    · exact zero 0
    · exact Prod.ext (zero 1) (zero 2)
  let selected : Fin 4 → Fin 8 := Fin.cons 0 (Fin.succ ∘ index)
  have selectedInj : Function.Injective selected := by
    intro i j h
    revert h
    refine Fin.cases ?_ (fun a => ?_) i
    · refine Fin.cases (fun _ => rfl) (fun b h => ?_) j
      change 0 = (index b).succ at h
      exact ((Fin.succ_ne_zero _) h.symm).elim
    · refine Fin.cases (fun h => ?_) (fun b h => ?_) j
      · simp [selected] at h
      · apply congrArg Fin.succ
        have e : index a = index b := Fin.succ_injective _ h
        exact E.injective (inj e)
  let cast : Fin 4 → Fin 8 := Fin.castLE (by decide : 4 ≤ 8)
  obtain ⟨P, same⟩ := Equiv.Perm.exists_extending_pair cast selected
    (Fin.castLE_injective _) selectedInj
  let b : Fin 8 → V := fun i => points (P i)
  have bGood : UMS b := by
    apply ums_of_reindex b P.symm
    simpa [b] using good
  apply extendable_transport 4 (label 4 [0, 1, 7, 49]) (fun i => b (cast i))
    f (points 0) (Equiv.refl _) (Finite.injective_iff_surjective.mp fInj) _ (prefix4_extendable b bGood)
  intro i
  change points 0 + f (label 4 [0, 1, 7, 49] i) = points (P (cast i))
  rw [same]
  fin_cases i <;> simp [selected, f, affineLinear, label, decodePoint, v, d, index] <;> rfl

end GenkinRankThree

#print axioms GenkinRankThree.anchored_sum_injective
#print axioms GenkinRankThree.anchored_span_top

#print axioms GenkinRankThree.normalized_extension_of_eight
