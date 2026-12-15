import Target

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro n hn
  let words := (Finset.univ : Finset (Fin n → Fin n)).filter
    (fun w => ∃ maxLetter : Fin n, ∀ a : Fin n,
      (∃ j : Fin n, w j = a) ↔ a ≤ maxLetter)
  let weight (a : Fin n) : ℚ := (a.val : ℚ) + 1
  change (∑ w ∈ words, ∑ i, weight (w i)) / (n : ℚ) =
    ∑ w ∈ words, ∑ j ∈ Finset.univ.filter (fun j => w j = j), weight j
  have atPosition (i j : Fin n) :
      (∑ w ∈ words, if w i = j then weight j else 0) =
      ∑ w ∈ words, if w j = j then weight j else 0 := by
    let swapPositions : (Fin n → Fin n) ≃ (Fin n → Fin n) :=
      (Equiv.swap i j).arrowCongr (Equiv.refl (Fin n))
    have swapped (w : Fin n → Fin n) (k : Fin n) :
        swapPositions w k = w (Equiv.swap i j k) := by
      simp [swapPositions, Equiv.arrowCongr_apply]
    refine Finset.sum_equiv swapPositions ?_ ?_
    · intro w
      have occurs (a : Fin n) : (∃ k, w k = a) ↔ ∃ k, swapPositions w k = a := by
        constructor
        · rintro ⟨k, hk⟩
          exact ⟨Equiv.swap i j k, by simpa [swapped] using hk⟩
        · rintro ⟨k, hk⟩
          exact ⟨Equiv.swap i j k, by simpa only [swapped] using hk⟩
      simp only [words, Finset.mem_filter, Finset.mem_univ, true_and]
      simp_rw [← occurs]
    · intro w _
      rw [swapped, Equiv.swap_apply_right]
  have expand (w : Fin n → Fin n) (i : Fin n) :
      weight (w i) = ∑ j : Fin n, if w i = j then weight j else 0 := by
    simp [Finset.sum_ite_eq]
  have regroup :
      (∑ w ∈ words, ∑ i, weight (w i)) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ w ∈ words, if w i = j then weight j else 0 := by
    simp_rw [expand]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  have replacePosition :
      (∑ i : Fin n, ∑ j : Fin n, ∑ w ∈ words, if w i = j then weight j else 0) =
        ∑ _ : Fin n, ∑ j : Fin n, ∑ w ∈ words, if w j = j then weight j else 0 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact atPosition i j
  rw [regroup, replacePosition]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_filter]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))) (t := words)]
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  exact mul_div_cancel_left₀ _ hnQ
