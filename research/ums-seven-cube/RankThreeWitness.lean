import Target

namespace GenkinRankThree

abbrev V := ZMod 7 × ZMod 7 × ZMod 7

def family : Fin 7 → V :=
  ![(0, 0, 0), (1, 0, 0), (3, 0, 0), (0, 1, 0), (0, 3, 0), (0, 0, 1), (0, 0, 3)]

private theorem pair_of_small_mass (u v : ℕ) (h : u + v ≤ 3)
    (he : (u : ZMod 7) + v * 3 = 4) : u = 1 ∧ v = 1 := by
  have hu : u ≤ 3 := by omega
  have hv : v ≤ 3 := by omega
  interval_cases u <;> interval_cases v <;>
    first | omega | (exfalso; revert he; decide)

theorem family_ums (k : Fin 7 → ℕ) (mass : ∑ i, k i = 7)
    (sum_eq : (∑ i, k i • family i) = ∑ i, family i) : k = (fun _ => 1) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at mass
  have h1 := congrArg (fun v : V => v.1) sum_eq
  have h2 := congrArg (fun v : V => v.2.1) sum_eq
  have h3 := congrArg (fun v : V => v.2.2) sum_eq
  simp [Fin.sum_univ_succ, family, nsmul_eq_mul] at h1 h2 h3
  have b1 : 2 ≤ k 1 + k 2 := by
    by_contra! h
    obtain ⟨e1, e2⟩ := pair_of_small_mass (k 1) (k 2) (by omega) h1
    omega
  have b2 : 2 ≤ k 3 + k 4 := by
    by_contra! h
    obtain ⟨e3, e4⟩ := pair_of_small_mass (k 3) (k 4) (by omega) h2
    omega
  have b3 : 2 ≤ k 5 + k 6 := by
    by_contra! h
    obtain ⟨e5, e6⟩ := pair_of_small_mass (k 5) (k 6) (by omega) h3
    omega
  norm_num at mass h1 h2 h3 b1 b2 b3
  obtain ⟨e1, e2⟩ := pair_of_small_mass (k 1) (k 2) (by omega) h1
  obtain ⟨e3, e4⟩ := pair_of_small_mass (k 3) (k 4) (by omega) h2
  obtain ⟨e5, e6⟩ := pair_of_small_mass (k 5) (k 6) (by omega) h3
  have e0 : k 0 = 1 := by omega
  funext i
  fin_cases i <;> assumption

end GenkinRankThree

#print axioms GenkinRankThree.family_ums
