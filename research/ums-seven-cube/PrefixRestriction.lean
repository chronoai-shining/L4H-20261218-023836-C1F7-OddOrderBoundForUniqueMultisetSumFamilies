import OrbitCertificate

open GenkinExtension

namespace GenkinRankThree

/-- Every initial segment of a UMS family has unique multiset sums. -/
theorem ums_of_prefix {G : Type*} [AddCommGroup G] {n m : ℕ}
    (bound : n ≤ m) (g : Fin m → G) (good : UMS g) :
    UMS (fun i : Fin n => g (Fin.castLE bound i)) := by
  induction m with
  | zero =>
    have eq : n = 0 := Nat.eq_zero_of_le_zero bound
    subst n
    exact good
  | succ m ih =>
    by_cases h : n ≤ m
    · have gi : UMS (Fin.init g) := by
        refine ums_of_snoc (Fin.init g) (g (Fin.last m)) ?_
        rwa [Fin.snoc_init_self]
      have hi := ih h (Fin.init g) gi
      convert hi using 1
      funext i
      rfl
    · have eq : n = m + 1 := by omega
      subst n
      exact good

end GenkinRankThree

#print axioms GenkinRankThree.ums_of_prefix
