import Target

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro n F covering fourWise
  change F ⊆ subsetFamilyClosure F ∧ isDownwardClosed (subsetFamilyClosure F) ∧
    coversGround (subsetFamilyClosure F) ∧ isFourWiseUnion (subsetFamilyClosure F) ∧
    ∀ x : Fin n, vertexDegree F x ≤ vertexDegree (subsetFamilyClosure F) x
  have memClosure (B : Finset (Fin n)) :
      B ∈ subsetFamilyClosure F ↔ ∃ A ∈ F, B ⊆ A := by
    simp [subsetFamilyClosure, Finset.mem_biUnion]
  have included : F ⊆ subsetFamilyClosure F := by
    intro A hA
    exact (memClosure A).mpr ⟨A, hA, Finset.Subset.rfl⟩
  refine ⟨included, ?_, ?_, ?_, ?_⟩
  · intro A hA B hBA
    obtain ⟨C, hC, hAC⟩ := (memClosure A).mp hA
    exact (memClosure B).mpr ⟨C, hC, hBA.trans hAC⟩
  · intro x
    obtain ⟨A, hA, hx⟩ := covering x
    exact ⟨A, included hA, hx⟩
  · intro A hA full
    choose B hB subsets using fun i => (memClosure (A i)).mp (hA i)
    apply fourWise B hB
    apply Finset.eq_univ_of_forall
    intro x
    have hx : x ∈ Finset.univ.biUnion A := full ▸ Finset.mem_univ x
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨i, hi, subsets i hxi⟩
  · intro x
    exact Finset.card_le_card (Finset.filter_subset_filter _ included)
