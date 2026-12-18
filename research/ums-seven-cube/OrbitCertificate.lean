import ExtensionCriterion
import RankThreeWitness

open GenkinExtension
open scoped BigOperators

namespace GenkinRankThree

def decodePoint (code : ℕ) : V :=
  (↑(code % 7), ↑(code / 7 % 7), ↑(code / 49 % 7))

def encodePoint (v : V) : Fin 343 :=
  ⟨v.1.val + 7 * v.2.1.val + 49 * v.2.2.val, by
    have h0 := ZMod.val_lt v.1
    have h1 := ZMod.val_lt v.2.1
    have h2 := ZMod.val_lt v.2.2
    omega⟩

theorem decode_encode (v : V) : decodePoint (encodePoint v).val = v := by
  have h0 := ZMod.val_lt v.1
  have h1 := ZMod.val_lt v.2.1
  have h2 := ZMod.val_lt v.2.2
  have hx : (encodePoint v).val % 7 = v.1.val := by dsimp [encodePoint]; omega
  have hy : (encodePoint v).val / 7 % 7 = v.2.1.val := by dsimp [encodePoint]; omega
  have hz : (encodePoint v).val / 49 % 7 = v.2.2.val := by dsimp [encodePoint]; omega
  simp [decodePoint, hx, hy, hz]

theorem ums_of_map_add {G H : Type*} [AddCommGroup G] [AddCommGroup H] {n : ℕ}
    (f : G →+ H) (base : H) (a : Fin n → G)
    (good : UMS (fun i => base + f (a i))) : UMS a := by
  intro k hmass hsum
  apply good k hmass
  simp only [nsmul_add, Finset.sum_add_distrib, ← Finset.sum_smul, ← map_nsmul, ← map_sum, hsum]
  rw [hmass, Finset.sum_const, Finset.card_univ, Fintype.card_fin]

theorem ums_of_reindex {G : Type*} [AddCommGroup G] {n : ℕ}
    (a : Fin n → G) (σ : Equiv.Perm (Fin n)) (good : UMS (fun i => a (σ i))) : UMS a := by
  intro k hmass hsum
  have hmass' : ∑ i, k (σ i) = n := (Equiv.sum_comp σ k).trans hmass
  have hsum' : (∑ i, k (σ i) • a (σ i)) = ∑ i, a (σ i) := by
    rw [Equiv.sum_comp σ a]
    exact (Equiv.sum_comp σ (fun i => k i • a i)).trans hsum
  have eq := good (fun i => k (σ i)) hmass' hsum'
  funext i
  have hi := congrFun eq (σ.symm i)
  simpa only [Equiv.apply_symm_apply] using hi

/-- Affine reindexing preserves the conclusion in the direction needed to reject an extension. -/
theorem ums_transport {G H : Type*} [AddCommGroup G] [AddCommGroup H] {n : ℕ}
    (a : Fin n → G) (b : Fin n → H) (f : G →+ H) (base : H)
    (σ : Equiv.Perm (Fin n)) (map : ∀ i, base + f (a i) = b (σ i))
    (good : UMS b) : UMS a := by
  have reindexed : UMS (fun i => b (σ i)) := by
    apply ums_of_reindex (fun i => b (σ i)) σ.symm
    simpa only [Equiv.apply_symm_apply] using good
  exact ums_of_map_add f base a (funext map ▸ reindexed)

theorem ums_of_snoc {G : Type*} [AddCommGroup G] {n : ℕ}
    (a : Fin n → G) (b : G) (good : UMS (Fin.snoc a b)) : UMS a := by
  intro k hmass hsum
  have eq := good (Fin.snoc k 1) (by simp [Fin.sum_univ_castSucc, hmass])
    (by simp [Fin.sum_univ_castSucc, hsum])
  funext i
  have atI := congrFun eq i.castSucc
  simpa using atI

def label (n : ℕ) (codes : List ℕ) (i : Fin n) : V :=
  decodePoint (codes.getD i.val 0)

def extension (n : ℕ) (codes : List ℕ) (x : Fin 343) : Fin (n + 1) → V :=
  Fin.snoc (label n codes) (decodePoint x.val)

def digits {n : ℕ} (packed : ℕ) (i : Fin n) : ℕ := packed / (16 ^ i.val) % 16

def permutationCandidate (n packed : ℕ) (i : Fin n) : Fin n :=
  ⟨digits packed i % n, Nat.mod_lt _ i.pos⟩

def affineLinear (u v w : V) : V →+ V where
  toFun z := z.1 • u + z.2.1 • v + z.2.2 • w
  map_zero' := by simp
  map_add' a b := by
    change (a.1 + b.1) • u + (a.2.1 + b.2.1) • v + (a.2.2 + b.2.2) • w =
      (a.1 • u + a.2.1 • v + a.2.2 • w) + (b.1 • u + b.2.1 • v + b.2.2 • w)
    simp only [add_smul]
    abel

def determinant (u v w : V) : ZMod 7 :=
  u.1 * (v.2.1 * w.2.2 - v.2.2 * w.2.1) -
  v.1 * (u.2.1 * w.2.2 - u.2.2 * w.2.1) +
  w.1 * (u.2.1 * v.2.2 - u.2.2 * v.2.1)

theorem affineLinear_surj (u v w : V) (hd : determinant u v w ≠ 0) :
    Function.Surjective (affineLinear u v w) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro x
  refine ⟨(determinant x v w / determinant u v w,
    determinant u x w / determinant u v w, determinant u v x / determinant u v w), ?_⟩
  apply Prod.ext
  · change determinant x v w / determinant u v w * u.1 +
      determinant u x w / determinant u v w * v.1 +
      determinant u v x / determinant u v w * w.1 = x.1
    field_simp [hd]
    unfold determinant
    ring
  · apply Prod.ext
    · change determinant x v w / determinant u v w * u.2.1 +
        determinant u x w / determinant u v w * v.2.1 +
        determinant u v x / determinant u v w * w.2.1 = x.2.1
      field_simp [hd]
      unfold determinant
      ring
    · change determinant x v w / determinant u v w * u.2.2 +
        determinant u x w / determinant u v w * v.2.2 +
        determinant u v x / determinant u v w * w.2.2 = x.2.2
      field_simp [hd]
      unfold determinant
      ring

def extendPermutation {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.snoc (fun i => (σ i).castSucc) (Fin.last n)
  invFun := Fin.snoc (fun i => (σ.symm i).castSucc) (Fin.last n)
  left_inv i := by
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  right_inv i := by
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

/-- There is a sequence of `k` further labels whose addition preserves unique multiset sums. -/
def Extendable : (k n : ℕ) → (Fin n → V) → Prop
  | 0, _, a => UMS a
  | k + 1, _, a => ∃ x : V, Extendable k _ (Fin.snoc a x)

theorem ums_of_extendable {k n : ℕ} {a : Fin n → V} (h : Extendable k n a) : UMS a := by
  induction k generalizing n with
  | zero => exact h
  | succ k ih =>
    obtain ⟨x, more⟩ := h
    exact ums_of_snoc _ x (ih more)

theorem extendable_transport (k : ℕ) {n : ℕ} (a b : Fin n → V) (f : V →+ V) (base : V)
    (σ : Equiv.Perm (Fin n)) (surj : Function.Surjective f)
    (map : ∀ i, base + f (a i) = b (σ i)) (h : Extendable k n b) : Extendable k n a := by
  induction k generalizing n with
  | zero => exact ums_transport a b f base σ map h
  | succ k ih =>
    obtain ⟨y, more⟩ := h
    obtain ⟨x, hx⟩ := surj (y - base)
    refine ⟨x, ih (Fin.snoc a x) (Fin.snoc b y) (extendPermutation σ) ?_ more⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [extendPermutation, hx]
    · simpa [extendPermutation] using map j

inductive OrbitWitness
  | collision (multiplicities : ℕ)
  | transport (representative permutation base first second third : ℕ)

def collisionValid (n : ℕ) (codes : List ℕ) (x : Fin 343) (packed : ℕ) : Prop :=
  (∑ i : Fin (n + 1), digits packed i) = n + 1 ∧
  (∑ i : Fin (n + 1), digits packed i • extension n codes x i) =
    ∑ i : Fin (n + 1), extension n codes x i ∧
  ∃ i : Fin (n + 1), digits packed i ≠ 1

def transportValid (n : ℕ) (codes : List ℕ) (x : Fin 343) (next : List (List ℕ))
    (index permutation base first second third : ℕ) : Prop :=
  index < next.length ∧
  determinant (decodePoint first) (decodePoint second) (decodePoint third) ≠ 0 ∧
  Function.Injective (permutationCandidate (n + 1) permutation) ∧
  ∀ i : Fin (n + 1), decodePoint base +
      affineLinear (decodePoint first) (decodePoint second) (decodePoint third)
        (label (n + 1) (next.getD index []) i) =
    extension n codes x (permutationCandidate (n + 1) permutation i)

instance (n : ℕ) (codes : List ℕ) (x : Fin 343) (packed : ℕ) :
    Decidable (collisionValid n codes x packed) := by
  unfold collisionValid
  infer_instance

instance (n : ℕ) (codes : List ℕ) (x : Fin 343) (next : List (List ℕ))
    (index permutation base first second third : ℕ) :
    Decidable (transportValid n codes x next index permutation base first second third) := by
  unfold transportValid Function.Injective
  infer_instance

def validate (n : ℕ) (codes : List ℕ) (x : Fin 343) (next : List (List ℕ)) :
    OrbitWitness → Bool
  | .collision packed => decide (collisionValid n codes x packed)
  | .transport index permutation base first second third =>
    decide (transportValid n codes x next index permutation base first second third)

theorem validated_extension (n : ℕ) (codes : List ℕ) (x : Fin 343) (next : List (List ℕ))
    (witness : OrbitWitness) (valid : validate n codes x next witness = true)
    (k : ℕ) (h : Extendable k (n + 1) (extension n codes x)) :
    ∃ result ∈ next, Extendable k (n + 1) (label (n + 1) result) := by
  cases witness with
  | collision packed =>
    obtain ⟨mass, sumEq, i, wrong⟩ := of_decide_eq_true valid
    exact False.elim (wrong (congrFun (ums_of_extendable h (digits packed) mass sumEq) i))
  | transport index permutation base first second third =>
    obtain ⟨bound, det, injective, map⟩ := of_decide_eq_true valid
    let P : Equiv.Perm (Fin (n + 1)) := Equiv.ofBijective _ ⟨injective, Finite.injective_iff_surjective.mp injective⟩
    have member : next.getD index [] ∈ next := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem bound, Option.getD_some]
      exact List.getElem_mem bound
    exact ⟨_, member, extendable_transport k _ _ _ _ P (affineLinear_surj _ _ _ det) map h⟩

end GenkinRankThree

#print axioms GenkinRankThree.decode_encode
#print axioms GenkinRankThree.ums_transport
#print axioms GenkinRankThree.ums_of_snoc

#print axioms GenkinRankThree.validated_extension
