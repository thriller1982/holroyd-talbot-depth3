import Spider.Projection
import Spider.OrbitCounting

namespace Spider
open Config

noncomputable def rankSets (m r : Nat) : Family m :=
  select (Config.listing m).items (fun A => A.Independent ∧ A.rank = r)

noncomputable def star (r : Nat) (v : Vertex m) : Family m :=
  select (rankSets m r) (fun A => A.Has v)

theorem rankSets_mem {A : Config m} : A ∈ rankSets m r ↔ A.Independent ∧ A.rank = r := by
  rw [rankSets, mem_select]
  exact ⟨And.right, fun h => ⟨(Config.listing m).full A, h⟩⟩

theorem star_mem {A : Config m} {v : Vertex m} : A ∈ star r v ↔
    A.Independent ∧ A.rank = r ∧ A.Has v := by
  rw [star, mem_select, rankSets_mem, and_assoc]

theorem star_nodup (r : Nat) (v : Vertex m) : (star r v).Nodup :=
  nodup_select (nodup_select (Config.listing m).nodup _) _

theorem layer_rank_eq {A B : Config m} (h : layer A = layer B) : A.rank = B.rank := by
  have hd := layer_data h
  simp only [rank_profile, hd.1, hd.2 .middle, hd.2 .single, hd.2 .double]

theorem count_layers (F : Family m) : F.length =
    total (layerListing m).items (fun key => count F (fun A => layer A = key)) := by
  have h := count_split_fibres (layerListing m).nodup layer
    (G := F) (fun A _ => (layerListing m).full (layer A)) (fun _ => True)
  have eq (xs : List (Layer m)) : select xs (fun _ => True) = xs := by
    classical simp [select]
  rw [eq] at h
  simpa [count, indicator] using h

theorem count_orbit_family {F : Family m} (hF : F.Nodup) {A : Config m} {key : Layer m}
    (hkey : layer A = key) (hind : ∀ B ∈ F, B.Independent) :
    count F (fun B => layer B = key) = count (orbit A) (fun B => B ∈ F) := by
  rw [count_length, count_length]
  apply List.Perm.length_eq
  apply perm_of_mem_iff (nodup_select hF _) (nodup_select (orbit_nodup A) _)
  intro B
  rw [mem_select, mem_select, orbit_mem]
  constructor
  · intro h
    exact ⟨⟨hind B h.1, h.2.trans hkey.symm⟩, h.1⟩
  · intro h
    exact ⟨h.2, h.1.2.trans hkey⟩

theorem count_orbit_star {A : Config m} {key : Layer m}
    (hkey : layer A = key) (hr : A.rank = r) (v : Vertex m) :
    count (star r v) (fun B => layer B = key) = count (orbit A) (fun B => B.Has v) := by
  rw [count_length, count_length]
  apply List.Perm.length_eq
  apply perm_of_mem_iff (nodup_select (star_nodup _ _) _) (nodup_select (orbit_nodup A) _)
  intro B
  rw [mem_select, mem_select, orbit_mem, star_mem]
  constructor
  · intro h
    exact ⟨⟨h.1.1, h.2.trans hkey.symm⟩, h.1.2.2⟩
  · intro h
    exact ⟨⟨h.1.1, (layer_rank_eq h.1.2).trans hr, h.2⟩, h.1.2.trans hkey⟩

theorem endpoint_family_bound {F : Family m} {r : Nat} (hF : F.Nodup)
    (hind : ∀ A ∈ F, A.Independent ∧ A.rank = r)
    (hinter : ∀ A ∈ F, ∀ B ∈ F, A.EndpointMeets B) (hm : 2*r ≤ m+1)
    (j : Fin m) : F.length ≤ (star r (.leaf j)).length := by
  rw [count_layers F, count_layers (star r (.leaf j))]
  apply total_mono
  intro key _
  classical
  by_cases he : ∃ A ∈ F, layer A = key
  · obtain ⟨A, hA, hk⟩ := he
    rw [count_orbit_family hF hk (fun B hB => (hind B hB).1)]
    rw [count_orbit_star hk (hind A hA).2]
    exact orbit_ekr hA (hind A hA).2 (hind A hA).1 hm hinter j
  · rw [count_zero (fun A hA hK => he ⟨A, hA, hK⟩)]
    exact Nat.zero_le _

theorem positive_rank_has_vertex {A : Config m} (hr : 0 < A.rank) : ∃ v, A.Has v := by
  classical
  apply Classical.byContradiction
  intro hn
  have hc : A.centre = false := Bool.eq_false_iff.mpr (fun h => hn ⟨.centre, h⟩)
  have ha (i : Fin m) : A.arm i = .empty := by
    cases he : A.arm i with
    | empty => rfl
    | a => exact False.elim (hn ⟨.a i, by simp [Has, he, Arm.hasA]⟩)
    | b => exact False.elim (hn ⟨.b i, he⟩)
    | leaf => exact False.elim (hn ⟨.leaf i, by simp [Has, he, Arm.hasLeaf]⟩)
    | ends => exact False.elim (hn ⟨.leaf i, by simp [Has, he, Arm.hasLeaf]⟩)
  simp [rank, hc, Bool.toNat, ha, Arm.size, total_const] at hr

/-- Every fixed leaf is an extremal star throughout the conjectured rank range. -/
theorem holroydTalbot {m r : Nat} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hbound : r ≤ (m+1)/2) (F : Family m) (hF : F.Nodup)
    (hind : ∀ A ∈ F, A.Independent ∧ A.rank = r)
    (hinter : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → A.Meets B) (j : Fin m) :
    F.length ≤ (star r (.leaf j)).length := by
  classical
  have hg : Good F r := ⟨hF, hind, fun A hA B hB => by
    by_cases h : A = B
    · subst B
      have hR := (hind A hA).2
      obtain ⟨v, hv⟩ := positive_rank_has_vertex (A := A) (by omega)
      exact ⟨v, hv, hv⟩
    · exact hinter A hA B hB h⟩
  obtain ⟨G, hG, hlen, hs⟩ := normalize hg
  rw [← hlen]
  have domain : 1 ≤ m ∧ 2*r ≤ m+1 := ⟨hm, by omega⟩
  exact endpoint_family_bound hG.1 hG.2.1
    (fun A hA B hB => endpoint_intersection hG hs domain.2 hA hB) domain.2 j

theorem leaf_star_maximum {m r : Nat} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hbound : r ≤ (m+1)/2) (v : Vertex m) (j : Fin m) :
    (star r v).length ≤ (star r (.leaf j)).length :=
  holroydTalbot hm hr hbound (star r v) (star_nodup r v)
    (fun _ hA => ⟨(star_mem.mp hA).1, (star_mem.mp hA).2.1⟩)
    (fun _ hA _ hB _ => ⟨v, (star_mem.mp hA).2.2, (star_mem.mp hB).2.2⟩) j

/-- The paired layer ratio, in integral form, for a family whose members already
have only endpoints. The hypothesis on the representative specifies the layer. -/
theorem paired_layer_bound {F : Family m} {A : Config m} (hA : A ∈ F)
    (hind : A.Independent) (hc : A.centre = false) (hb : Profile A .middle = 0)
    (hbound : 2 * (Profile A .single + 2 * Profile A .double) ≤ m+1)
    (hinter : ∀ B ∈ F, ∀ C ∈ F, B.EndpointMeets C) (j : Fin m) :
    (2*m) * count (orbit A) (fun B => B ∈ F) ≤
      (orbit A).length * (Profile A .single + 2 * Profile A .double) := by
  have hr : A.rank = Profile A .single + 2 * Profile A .double := by
    simp [rank_profile, hc, hb, Bool.toNat, Nat.mul_comm]
  have h := orbit_ekr hA hr hind hbound hinter j
  have hstar := orbit_unrooted_star A hc j
  rw [Nat.mul_comm 2 (Profile A .double), ← hstar]
  exact Nat.mul_le_mul_left _ h

end Spider
