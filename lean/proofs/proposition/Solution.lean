import Target
import Mathlib.Tactic.FinCases

/-- Example 5.4 of arXiv:2504.09368v1 gives the permutation rack on two elements. -/
theorem wishpool_solution : wishpool_target_prop := by
  let flip : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let right : Fin 2 → Equiv.Perm (Fin 2) := fun _ => flip
  refine ⟨2, right, Finset.univ, by decide, ?_, ?_, ?_, ?_⟩
  · intro x y z
    rfl
  · intro x y
    by_cases h : x = y
    · exact ⟨1, Subgroup.one_mem _, h⟩
    · refine ⟨flip, Subgroup.subset_closure ⟨0, rfl⟩, ?_⟩
      fin_cases x <;> fin_cases y <;> first | (exact (h rfl).elim) | decide
  · refine ⟨?_, ?_⟩
    · intro a ha b hb
      rfl
    · intro D hD hsubset
      exact Finset.Subset.antisymm (Finset.subset_univ D) hsubset
  · decide
