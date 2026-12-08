import Spider.Model

namespace Spider
open Config

def Arm.meets (x y : Arm) : Prop :=
  (x.hasA ∧ y.hasA) ∨ (x = .b ∧ y = .b) ∨ (x.hasLeaf ∧ y.hasLeaf)

theorem meets_iff (A B : Config m) : A.Meets B ↔
    (A.centre = true ∧ B.centre = true) ∨ ∃ i, (A.arm i).meets (B.arm i) := by
  constructor
  · rintro ⟨v, hA, hB⟩
    cases v with
    | centre => exact .inl ⟨hA, hB⟩
    | a i => exact .inr ⟨i, .inl ⟨hA, hB⟩⟩
    | b i => exact .inr ⟨i, .inr (.inl ⟨hA, hB⟩)⟩
    | leaf i => exact .inr ⟨i, .inr (.inr ⟨hA, hB⟩)⟩
  · rintro (⟨hc, hd⟩ | ⟨i, h | h | h⟩)
    · exact ⟨.centre, hc, hd⟩
    · exact ⟨.a i, h.1, h.2⟩
    · exact ⟨.b i, h.1, h.2⟩
    · exact ⟨.leaf i, h.1, h.2⟩

theorem meets_symm {A B : Config m} (h : A.Meets B) : B.Meets A := by
  obtain ⟨v, hA, hB⟩ := h
  exact ⟨v, hB, hA⟩

def BMove (i : Fin m) (A : Config m) : Config m := A.update i .leaf

def RootMove (i : Fin m) (A : Config m) : Config m :=
  ⟨false, (A.update i (if A.arm i = .b then .ends else .leaf)).arm⟩

def BEligible (i : Fin m) (A : Config m) : Prop := A.arm i = .b

def RootEligible (i : Fin m) (A : Config m) : Prop :=
  A.centre = true ∧ (A.arm i = .empty ∨ A.arm i = .b)

theorem BMove_inj {i : Fin m} {A B : Config m} (ha : BEligible i A)
    (hb : BEligible i B) (he : BMove i A = BMove i B) : A = B := by
  have hc : (BMove i A).centre = (BMove i B).centre := congrArg Config.centre he
  refine eq_of_centre_arm hc fun j => ?_
  by_cases h : j = i
  · subst j; exact ha.trans hb.symm
  · simpa [BMove, h] using congrArg (fun C => C.arm j) he

@[simp] theorem RootMove_centre (i : Fin m) (A : Config m) :
    (RootMove i A).centre = false := rfl

@[simp] theorem RootMove_self (i : Fin m) (A : Config m) :
    (RootMove i A).arm i = (if A.arm i = .b then .ends else .leaf) := by
  simp [RootMove]

@[simp] theorem RootMove_other (i j : Fin m) (A : Config m) (h : j ≠ i) :
    (RootMove i A).arm j = A.arm j := by simp [RootMove, h]

theorem RootMove_inj {i : Fin m} {A B : Config m} (ha : RootEligible i A)
    (hb : RootEligible i B) (he : RootMove i A = RootMove i B) : A = B := by
  refine eq_of_centre_arm (ha.1.trans hb.1.symm) fun j => ?_
  by_cases h : j = i
  · subst j
    have hv := congrArg (fun C => C.arm i) he
    simp only [RootMove_self] at hv
    rcases ha.2 with ha | ha <;> rcases hb.2 with hb | hb <;> simp [ha, hb] at hv ⊢
  · simpa [h] using congrArg (fun C => C.arm j) he

theorem BMove_data {i : Fin m} {A : Config m} (ha : BEligible i A) (hi : A.Independent) :
    (BMove i A).Independent ∧ (BMove i A).rank = A.rank ∧
      (BMove i A).leaves = A.leaves + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro hc j
    by_cases h : j = i
    · subst j; simp [BMove, Arm.hasA]
    · simpa [BMove, h] using hi (show A.centre = true from hc) j
  · have hh := A.update_rank i .leaf
    simp [BEligible] at ha
    simpa [BMove, ha, Arm.size] using hh
  · have hh := A.update_leaves i .leaf
    simpa [BMove, show A.arm i = .b from ha, Arm.leafCount] using hh

theorem RootMove_data {i : Fin m} {A : Config m} (ha : RootEligible i A) :
    (RootMove i A).Independent ∧ (RootMove i A).rank = A.rank ∧
      (RootMove i A).leaves = A.leaves + 1 := by
  refine ⟨fun h => by simp at h, ?_, ?_⟩
  · have hh := A.update_rank i (if A.arm i = .b then .ends else .leaf)
    have hr : (A.update i (if A.arm i = .b then .ends else .leaf)).rank =
        1 + (RootMove i A).rank := by simp [rank, RootMove, update, ha.1, Bool.toNat]
    rw [hr] at hh
    rcases ha.2 with hh' | hh' <;> simp [hh', Arm.size] at hh <;> omega
  · have hh := A.update_leaves i (if A.arm i = .b then .ends else .leaf)
    rcases ha.2 with hh' | hh' <;> simpa [leaves, RootMove, hh', Arm.leafCount] using hh

abbrev Family (m : Nat) := List (Config m)

def Good (F : Family m) (r : Nat) : Prop :=
  F.Nodup ∧ (∀ A ∈ F, A.Independent ∧ A.rank = r) ∧
  (∀ A ∈ F, ∀ B ∈ F, A.Meets B)

def Closed (F : Family m) (eligible : Config m → Prop) (move : Config m → Config m) : Prop :=
  ∀ A ∈ F, eligible A → move A ∈ F

noncomputable def moved (F : Family m) (eligible : Config m → Prop)
    (move : Config m → Config m) (A : Config m) : Config m := by
  classical
  exact if eligible A ∧ move A ∉ F then move A else A

noncomputable def shrink (F : Family m) (eligible : Config m → Prop)
    (move : Config m → Config m) : Family m := F.map (moved F eligible move)

theorem shrink_good {F : Family m} {r : Nat} {eligible : Config m → Prop}
    {move : Config m → Config m} (hg : Good F r)
    (hinj : ∀ {A B}, eligible A → eligible B → move A = move B → A = B)
    (hproperties : ∀ A ∈ F, eligible A → (move A).Independent ∧ (move A).rank = A.rank)
    (hboth : ∀ A ∈ F, ∀ B ∈ F, eligible A → eligible B → (move A).Meets (move B))
    (hone : ∀ A ∈ F, ∀ B ∈ F, eligible A → (eligible B → move B ∈ F) → (move A).Meets B) :
    Good (shrink F eligible move) r := by
  classical
  refine ⟨nodup_map_on _ hg.1 ?_, ?_, ?_⟩
  · intro A hA B hB he
    simp only [moved] at he
    split at he <;> rename_i ha <;> split at he <;> rename_i hb
    · exact hinj ha.1 hb.1 he
    · exact False.elim (ha.2 (he ▸ hB))
    · exact False.elim (hb.2 (he.symm ▸ hA))
    · exact he
  · intro C hC
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hC
    unfold moved
    split
    · rename_i h
      have hh := hproperties A hA h.1
      exact ⟨hh.1, hh.2.trans (hg.2.1 A hA).2⟩
    · exact hg.2.1 A hA
  · intro C hC D hD
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hC
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hD
    simp only [moved]
    split <;> rename_i ha <;> split <;> rename_i hb
    · exact hboth A hA B hB ha.1 hb.1
    · exact hone A hA B hB ha.1 (fun h => Classical.byContradiction fun hn => hb ⟨h, hn⟩)
    · exact meets_symm (hone B hB A hA hb.1 (fun h => Classical.byContradiction fun hn => ha ⟨h, hn⟩))
    · exact hg.2.2 A hA B hB

theorem shrink_length (F : Family m) (eligible : Config m → Prop)
    (move : Config m → Config m) : (shrink F eligible move).length = F.length := by
  simp [shrink]

theorem shrink_progress {F : Family m} {eligible : Config m → Prop}
    {move : Config m → Config m} (hn : ¬ Closed F eligible move)
    (h : ∀ A ∈ F, eligible A → A.leaves < (move A).leaves) :
    total F Config.leaves < total (shrink F eligible move) Config.leaves := by
  classical
  rw [shrink, total_map]
  apply total_lt
  · intro A hA
    unfold moved
    split
    · rename_i ht; exact Nat.le_of_lt (h A hA ht.1)
    · exact Nat.le_refl _
  · have hh : ∃ A ∈ F, eligible A ∧ move A ∉ F := by
      apply Classical.byContradiction
      intro he
      apply hn
      intro A hA hE
      exact Classical.byContradiction (fun h => he ⟨A, hA, hE, h⟩)
    obtain ⟨A, hA, he, hm⟩ := hh
    exact ⟨A, hA, by simpa [moved, he, hm] using h A hA he⟩

theorem B_shrink_good {F : Family m} (hg : Good F r) (i : Fin m) :
    Good (shrink F (BEligible i) (BMove i)) r := by
  apply shrink_good hg (fun ha hb he => BMove_inj ha hb he)
  · intro A hA he
    have h := BMove_data he (hg.2.1 A hA).1
    exact ⟨h.1, h.2.1⟩
  · intro A _ B _ _ _
    exact ⟨.leaf i, by simp [Has, BMove, Arm.hasLeaf], by simp [Has, BMove, Arm.hasLeaf]⟩
  · intro A hA B hB ha hstay
    by_cases he : BEligible i B
    · have h := (meets_iff A (BMove i B)).mp (hg.2.2 A hA _ (hstay he))
      apply (meets_iff _ _).mpr
      rcases h with hc | ⟨j, hj⟩
      · exact .inl hc
      · by_cases hji : j = i
        · subst j
          simp [BMove, show A.arm i = .b from ha, Arm.meets, Arm.hasA, Arm.hasLeaf] at hj
        · exact .inr ⟨j, by simpa [BMove, hji] using hj⟩
    · have h := (meets_iff A B).mp (hg.2.2 A hA B hB)
      apply (meets_iff _ _).mpr
      rcases h with hc | ⟨j, hj⟩
      · exact .inl hc
      · by_cases hji : j = i
        · subst j
          simp [show A.arm i = .b from ha, Arm.meets, Arm.hasA, Arm.hasLeaf, BEligible] at hj he
          exact False.elim (he hj)
        · exact .inr ⟨j, by simpa [BMove, hji] using hj⟩

theorem rootMove_leaf (A : Config m) (i : Fin m) : (RootMove i A).Has (.leaf i) := by
  change ((RootMove i A).arm i).hasLeaf
  rw [RootMove_self]
  split <;> simp [Arm.hasLeaf]

theorem rootEligible_hasLeaf_or_move {A : Config m} (ind : A.Independent)
    (hc : A.centre = true) (i : Fin m) : (A.arm i).hasLeaf ∨ RootEligible i A := by
  have ha := ind hc i
  cases h : A.arm i <;> simp [RootEligible, hc, h, Arm.hasLeaf, Arm.hasA] at ha ⊢

theorem Root_shrink_good {F : Family m} (hg : Good F r)
    (stable : ∀ i, Closed F (BEligible i) (BMove i)) (i : Fin m) :
    Good (shrink F (RootEligible i) (RootMove i)) r := by
  apply shrink_good hg (fun ha hb he => RootMove_inj ha hb he)
  · intro A _ he
    have h := RootMove_data he
    exact ⟨h.1, h.2.1⟩
  · intro A _ B _ _ _
    exact ⟨.leaf i, rootMove_leaf A i, rootMove_leaf B i⟩
  · intro A hA B hB ha hstay
    by_cases hBc : B.centre = true
    · rcases rootEligible_hasLeaf_or_move (hg.2.1 B hB).1 hBc i with hL | he
      · exact ⟨.leaf i, rootMove_leaf A i, hL⟩
      · have h := (meets_iff A (RootMove i B)).mp (hg.2.2 A hA _ (hstay he))
        apply (meets_iff _ _).mpr
        rcases h with hc | ⟨j, hj⟩
        · simp at hc
        · by_cases hji : j = i
          · subst j
            rcases ha.2 with ha | ha <;> rcases he.2 with hb | hb <;>
              simp [ha, hb, Arm.meets, Arm.hasA, Arm.hasLeaf] at hj
          · exact .inr ⟨j, by simpa [hji] using hj⟩
    · have h := (meets_iff A B).mp (hg.2.2 A hA B hB)
      apply (meets_iff _ _).mpr
      rcases h with hc | ⟨j, hj⟩
      · exact False.elim (hBc hc.2)
      · by_cases hji : j = i
        · subst j
          have hb : BEligible i B := by
            rcases ha.2 with ha | ha
            · simp [ha, Arm.meets, Arm.hasA, Arm.hasLeaf] at hj
            · simpa [ha, BEligible, Arm.meets, Arm.hasA, Arm.hasLeaf] using hj
          have hh := (meets_iff A (BMove i B)).mp (hg.2.2 A hA _ (stable i B hB hb))
          rcases hh with hc | ⟨j, hj⟩
          · exact False.elim (hBc hc.2)
          · by_cases hji : j = i
            · subst j
              rcases ha.2 with ha | ha <;>
                simp [BMove, ha, Arm.meets, Arm.hasA, Arm.hasLeaf] at hj
            · exact .inr ⟨j, by simpa [BMove, hji] using hj⟩
        · exact .inr ⟨j, by simpa [hji] using hj⟩

theorem leaves_le_rank (A : Config m) : A.leaves ≤ A.rank := by
  have h : total (indices m) (fun i => (A.arm i).leafCount) ≤
      total (indices m) (fun i => (A.arm i).size) := by
    apply total_mono
    intro i _
    cases A.arm i <;> decide
  unfold leaves rank
  omega

theorem leaf_total_bound {F : Family m} (hg : Good F r) :
    total F Config.leaves ≤ F.length * r := by
  have h := total_mono (xs := F) (f := Config.leaves) (g := fun _ => r) (fun A hA =>
    (hg.2.1 A hA).2 ▸ leaves_le_rank A)
  have e : total F (fun _ => r) = F.length * r := by
    clear hg h
    induction F with
    | nil => simp
    | cons A F ih => simp [ih, Nat.add_mul, Nat.add_comm]
  exact e ▸ h

def Stable (F : Family m) : Prop :=
  (∀ i, Closed F (BEligible i) (BMove i)) ∧
  (∀ i, Closed F (RootEligible i) (RootMove i))

theorem normalize {F : Family m} (hg : Good F r) :
    ∃ G : Family m, Good G r ∧ G.length = F.length ∧ Stable G := by
  classical
  suffices h : ∀ n (F : Family m), F.length * r - total F Config.leaves = n →
      Good F r → ∃ G : Family m, Good G r ∧ G.length = F.length ∧ Stable G from
    h _ F rfl hg
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro F he hg
    have next (eligible : Config m → Prop) (move : Config m → Config m)
        (hgood : Good (shrink F eligible move) r)
        (hprogress : total F Config.leaves < total (shrink F eligible move) Config.leaves) :
        ∃ G : Family m, Good G r ∧ G.length = F.length ∧ Stable G := by
      have hlen := shrink_length F eligible move
      have hb := leaf_total_bound hgood
      have ha := leaf_total_bound hg
      have hlt : (shrink F eligible move).length * r -
          total (shrink F eligible move) Config.leaves < n := by
        rw [hlen] at hb ⊢
        omega
      obtain ⟨G, hG, hs, ht⟩ := ih _ hlt _ rfl hgood
      exact ⟨G, hG, hs.trans hlen, ht⟩
    by_cases hB : ∀ i, Closed F (BEligible i) (BMove i)
    · by_cases hR : ∀ i, Closed F (RootEligible i) (RootMove i)
      · exact ⟨F, hg, rfl, hB, hR⟩
      · obtain ⟨i, hi⟩ := Classical.not_forall.mp hR
        exact next _ _ (Root_shrink_good hg hB i) (shrink_progress hi fun A _ ha => by
          rw [(RootMove_data ha).2.2]; omega)
    · obtain ⟨i, hi⟩ := Classical.not_forall.mp hB
      exact next _ _ (B_shrink_good hg i) (shrink_progress hi fun A hA ha => by
        rw [(BMove_data ha (hg.2.1 A hA).1).2.2]; omega)

end Spider
