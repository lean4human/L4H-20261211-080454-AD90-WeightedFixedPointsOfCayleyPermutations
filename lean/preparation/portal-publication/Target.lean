import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    ∀ n : ℕ, 1 ≤ n →
      let cayleyWords := (Finset.univ : Finset (Fin n → Fin n)).filter
        (fun w => ∃ maxLetter : Fin n, ∀ a : Fin n,
          (∃ j : Fin n, w j = a) ↔ a ≤ maxLetter)
      (Finset.sum cayleyWords (fun w =>
        Finset.sum (Finset.univ : Finset (Fin n)) (fun i => ((w i).val : ℚ) + 1))) /
        (n : ℚ) =
      Finset.sum cayleyWords (fun w =>
        Finset.sum (Finset.univ.filter (fun i : Fin n => w i = i))
          (fun i => (i.val : ℚ) + 1))
