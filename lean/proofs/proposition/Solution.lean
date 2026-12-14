import Target

theorem f296_len11 : ∃ steps : List (Fin 21),
    terracePlay f21Advance 0 steps ∧ f21Terminal steps ∧ steps.length = 11 :=
  ⟨[12, 5, 7, 1, 18, 8, 11, 6, 10, 15, 20], by
    unfold terracePlay terracePositions f21Terminal
    decide +kernel⟩

theorem f296_len13 : ∃ steps : List (Fin 21),
    terracePlay f21Advance 0 steps ∧ f21Terminal steps ∧ steps.length = 13 :=
  ⟨[12, 5, 7, 1, 18, 8, 11, 9, 2, 14, 6, 15, 16], by
    unfold terracePlay terracePositions f21Terminal
    decide +kernel⟩

theorem f296_len15 : ∃ steps : List (Fin 21),
    terracePlay f21Advance 0 steps ∧ f21Terminal steps ∧ steps.length = 15 :=
  ⟨[12, 5, 7, 1, 18, 8, 11, 9, 2, 14, 13, 16, 3, 6, 10], by
    unfold terracePlay terracePositions f21Terminal
    decide +kernel⟩

theorem f296_len17 : ∃ steps : List (Fin 21),
    terracePlay f21Advance 0 steps ∧ f21Terminal steps ∧ steps.length = 17 :=
  ⟨[12, 5, 7, 1, 18, 8, 11, 9, 2, 14, 13, 16, 3, 6, 20, 10, 19], by
    unfold terracePlay terracePositions f21Terminal
    decide +kernel⟩

theorem f296_len19 : ∃ steps : List (Fin 21),
    terracePlay f21Advance 0 steps ∧ f21Terminal steps ∧ steps.length = 19 :=
  ⟨[12, 5, 7, 1, 18, 8, 11, 9, 2, 14, 13, 16, 3, 19, 6, 10, 4, 15, 17], by
    unfold terracePlay terracePositions f21Terminal
    decide +kernel⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro ℓ hℓ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hℓ
  rcases hℓ with rfl | rfl | rfl | rfl | rfl
  · exact f296_len11
  · exact f296_len13
  · exact f296_len15
  · exact f296_len17
  · exact f296_len19
