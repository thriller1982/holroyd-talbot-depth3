import Spider.Compression

namespace Spider
open Config

theorem endpoint_meets_iff (A B : Config m) : A.EndpointMeets B ↔
    ∃ i, ((A.arm i).hasA ∧ (B.arm i).hasA) ∨ ((A.arm i).hasLeaf ∧ (B.arm i).hasLeaf) := by
  constructor
  · rintro ⟨v, hA, hB⟩
    cases v with
    | centre => exact False.elim hA
    | a i => exact ⟨i, .inl ⟨hA, hB⟩⟩
    | b i => exact False.elim hA
    | leaf i => exact ⟨i, .inr ⟨hA, hB⟩⟩
  · rintro ⟨i, ⟨hA, hB⟩ | ⟨hA, hB⟩⟩
    · exact ⟨.a i, hA, hB⟩
    · exact ⟨.leaf i, hA, hB⟩

theorem remove_shared_middle {F : Family m} (stable : Stable F)
    {B : Config m} (xs : List (Fin m)) {A : Config m} (hA : A ∈ F)
    (hn : ¬ A.EndpointMeets B) :
    ∃ C ∈ F, C.centre = A.centre ∧ ¬ C.EndpointMeets B ∧
      ∀ i ∈ xs, ¬ (C.arm i = .b ∧ B.arm i = .b) := by
  induction xs with
  | nil => exact ⟨A, hA, rfl, hn, fun _ h => nomatch h⟩
  | cons j xs ih =>
    obtain ⟨D, hD, hc, hE, hrest⟩ := ih
    by_cases h : D.arm j = .b ∧ B.arm j = .b
    · refine ⟨BMove j D, stable.1 j D hD h.1, hc, ?_, ?_⟩
      · intro hh
        obtain ⟨i, hi⟩ := (endpoint_meets_iff _ _).mp hh
        by_cases he : i = j
        · subst i; simp [h.2, Arm.hasA, Arm.hasLeaf] at hi
        · exact hE ((endpoint_meets_iff _ _).mpr ⟨i, by simpa [BMove, he] using hi⟩)
      · intro i hi hh
        by_cases he : i = j
        · subst i; simp [BMove] at hh
        · exact hrest i ((List.mem_cons.mp hi).resolve_left he)
            ⟨by simpa [BMove, he] using hh.1, hh.2⟩
    · refine ⟨D, hD, hc, hE, fun i hi => ?_⟩
      rcases List.mem_cons.mp hi with he | ht
      · subst i; exact h
      · exact hrest i ht

theorem joint_empty_arm {A B : Config m} (hac : A.centre = true) (hbc : B.centre = true)
    (hai : A.Independent) (hbi : B.Independent) (har : A.rank = r) (hbr : B.rank = r)
    (hbound : 2 * r ≤ m + 1) : ∃ j, A.arm j = .empty ∧ B.arm j = .empty := by
  classical
  apply Classical.byContradiction
  intro hn
  have h : total (indices m) (fun _ => 1) ≤
      total (indices m) (fun i => (A.arm i).size + (B.arm i).size) := by
    apply total_mono
    intro i _
    have hna := hai hac i
    have hnb := hbi hbc i
    cases ha : A.arm i <;> cases hb : B.arm i <;>
      simp [ha, hb, Arm.size, Arm.hasA] at hna hnb ⊢
    exact False.elim (hn ⟨i, ha, hb⟩)
  rw [total_one, length_indices, total_add] at h
  simp only [rank, hac, hbc, Bool.toNat] at har hbr
  change 1 + total (indices m) (fun i => (A.arm i).size) = r at har
  change 1 + total (indices m) (fun i => (B.arm i).size) = r at hbr
  omega

theorem endpoint_intersection {F : Family m} (hg : Good F r) (stable : Stable F)
    (hbound : 2 * r ≤ m + 1) {A B : Config m} (hA : A ∈ F) (hB : B ∈ F) :
    A.EndpointMeets B := by
  classical
  apply Classical.byContradiction
  intro hn
  obtain ⟨C, hC, _, hE, hmid⟩ := remove_shared_middle stable (indices m) hA hn
  have centre_only (D : Config m) (hD : D ∈ F) (he : ¬ D.EndpointMeets B)
      (hm : ∀ i, ¬ (D.arm i = .b ∧ B.arm i = .b)) : D.centre = true ∧ B.centre = true := by
    rcases (meets_iff D B).mp (hg.2.2 D hD B hB) with hc | ⟨i, h | h | h⟩
    · exact hc
    · exact False.elim (he ((endpoint_meets_iff _ _).mpr ⟨i, .inl h⟩))
    · exact False.elim (hm i h)
    · exact False.elim (he ((endpoint_meets_iff _ _).mpr ⟨i, .inr h⟩))
  have hcb := centre_only C hC hE (fun i => hmid i (mem_indices i))
  obtain ⟨j, hjC, hjB⟩ := joint_empty_arm hcb.1 hcb.2 (hg.2.1 C hC).1
    (hg.2.1 B hB).1 (hg.2.1 C hC).2 (hg.2.1 B hB).2 hbound
  have hR := stable.2 j C hC ⟨hcb.1, .inl hjC⟩
  have h := (meets_iff _ _).mp (hg.2.2 _ hR B hB)
  rcases h with hc | ⟨i, hi⟩
  · simp at hc
  · by_cases eq : i = j
    · subst i
      simp [hjB, Arm.meets, Arm.hasA, Arm.hasLeaf] at hi
    · have h' : (C.arm i).meets (B.arm i) := by simpa [eq] using hi
      rcases h' with ha | hb | hl
      · exact hE ((endpoint_meets_iff _ _).mpr ⟨i, .inl ha⟩)
      · exact hmid i (mem_indices i) hb
      · exact hE ((endpoint_meets_iff _ _).mpr ⟨i, .inr hl⟩)

end Spider
