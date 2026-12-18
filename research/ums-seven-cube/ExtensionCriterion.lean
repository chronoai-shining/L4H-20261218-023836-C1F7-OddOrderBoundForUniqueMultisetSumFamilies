import Target

namespace GenkinExtension

variable {G : Type*} [AddCommGroup G]

/-- Unique multiset sums in the formulation used by the admitted proposition. -/
def UMS {m : ℕ} (g : Fin m → G) : Prop :=
  ∀ k : Fin m → ℕ, (∑ i, k i) = m → (∑ i, k i • g i) = ∑ i, g i → k = fun _ => 1

/-- Sums of multisets of mass `size` formed from the labelled family. -/
def reachable {m : ℕ} (g : Fin m → G) (size : ℕ) (value : G) : Prop :=
  ∃ k : Fin m → ℕ, (∑ i, k i) = size ∧ (∑ i, k i • g i) = value

theorem sum_snoc {m : ℕ} (g : Fin m → G) (x : G) :
    (∑ i, Fin.snoc g x i) = (∑ i, g i) + x := by
  simp [Fin.sum_univ_castSucc]

private theorem mass_snoc {m : ℕ} (k : Fin m → ℕ) (s : ℕ) :
    (∑ i, Fin.snoc k s i) = (∑ i, k i) + s := by
  simp [Fin.sum_univ_castSucc]

private theorem value_snoc {m : ℕ} (k : Fin m → ℕ) (s : ℕ) (g : Fin m → G) (x : G) :
    (∑ i, Fin.snoc (α := fun _ => ℕ) k s i • Fin.snoc (α := fun _ => G) g x i) = (∑ i, k i • g i) + s • x := by
  simp [Fin.sum_univ_castSucc]

/-- Genkin's extension screen, with both exclusions in the same order as Section 8.2. -/
theorem ums_snoc_iff {m : ℕ} (g : Fin m → G) (x : G) (old : UMS g) :
    UMS (Fin.snoc g x) ↔
      ¬ reachable g (m + 1) ((∑ i, g i) + x) ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ m → ¬ reachable g (m - j) ((∑ i, g i) - j • x) := by
  constructor
  · intro good
    constructor
    · rintro ⟨k, hk, hsum⟩
      have collision := good (Fin.snoc k 0) (by rw [mass_snoc, hk, add_zero]) (by
        rw [value_snoc, hsum, zero_nsmul, add_zero, sum_snoc])
      have impossible := congrFun collision (Fin.last m)
      simp at impossible
    · intro j jp jm
      rintro ⟨k, hk, hsum⟩
      have collision := good (Fin.snoc k (j + 1)) (by rw [mass_snoc, hk]; omega) (by
        rw [value_snoc, hsum, sum_snoc, add_nsmul, one_nsmul]
        abel)
      have impossible := congrFun collision (Fin.last m)
      simp at impossible
      omega
  · rintro ⟨noZero, noMulti⟩ k hmass hvalue
    rw [← Fin.snoc_init_self k] at hmass hvalue ⊢
    rw [mass_snoc] at hmass
    rw [value_snoc, sum_snoc] at hvalue
    set c := Fin.init k
    generalize k (Fin.last m) = a at hmass hvalue ⊢
    rcases a with _ | a
    · exact False.elim (noZero ⟨c, by simpa using hmass, by simpa using hvalue⟩)
    · rcases a with _ | a
      · have eq : c = (fun _ => 1) := old c (by omega) (by simpa using hvalue)
        rw [eq]
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      · have positive : 1 ≤ a + 1 := by omega
        have bound : a + 1 ≤ m := by omega
        apply False.elim
        apply noMulti (a + 1) positive bound
        refine ⟨c, by omega, ?_⟩
        have rearranged := congrArg (fun y : G => y - (a + 1) • x - x) hvalue
        simp only [add_nsmul, one_nsmul] at rearranged
        simp only [sub_eq_add_neg, add_nsmul, one_nsmul]
        abel_nf at rearranged ⊢
        exact rearranged

/-- The dynamic programming step for the reachable sums used in the finite search. -/
theorem reachable_snoc_succ {m : ℕ} (g : Fin m → G) (x : G) (s : ℕ) (y : G) :
    reachable (Fin.snoc g x) (s + 1) y ↔
      reachable g (s + 1) y ∨ reachable (Fin.snoc g x) s (y - x) := by
  constructor
  · rintro ⟨k, hmass, hvalue⟩
    rw [← Fin.snoc_init_self k, mass_snoc] at hmass
    rw [← Fin.snoc_init_self k, value_snoc] at hvalue
    cases ha : k (Fin.last m) with
    | zero =>
      left
      exact ⟨Fin.init k, by simpa [ha] using hmass, by simpa [ha] using hvalue⟩
    | succ a =>
      right
      refine ⟨Fin.snoc (Fin.init k) a, ?_, ?_⟩
      · rw [mass_snoc]
        omega
      · rw [value_snoc]
        rw [ha, add_nsmul, one_nsmul, ← add_assoc] at hvalue
        exact eq_sub_of_add_eq hvalue
  · rintro (⟨k, hmass, hvalue⟩ | ⟨k, hmass, hvalue⟩)
    · exact ⟨Fin.snoc k 0, by simpa [mass_snoc] using hmass, by simpa [value_snoc] using hvalue⟩
    · rw [← Fin.snoc_init_self k, mass_snoc] at hmass
      rw [← Fin.snoc_init_self k, value_snoc] at hvalue
      refine ⟨Fin.snoc (Fin.init k) (k (Fin.last m) + 1), ?_, ?_⟩
      · rw [mass_snoc]
        omega
      · rw [value_snoc, add_nsmul, one_nsmul, ← add_assoc, hvalue, sub_add_cancel]

end GenkinExtension

#print axioms GenkinExtension.ums_snoc_iff

#print axioms GenkinExtension.reachable_snoc_succ
