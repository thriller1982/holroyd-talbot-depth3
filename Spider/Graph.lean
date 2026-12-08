import Spider.Theorem

namespace Spider
open Config

inductive Position where
  | first | middle | last
  deriving DecidableEq

def Position.listing : Listing Position where
  items := [.first, .middle, .last]
  nodup := by decide
  full := by intro x; cases x <;> decide

def armVertex (p : Fin m × Position) : Vertex m :=
  match p.2 with
  | .first => .a p.1
  | .middle => .b p.1
  | .last => .leaf p.1

def vertices (m : Nat) : List (Vertex m) :=
  .centre :: (CountingPair (indices m) Position.listing.items).map armVertex

theorem vertex_mem (v : Vertex m) : v ∈ vertices m := by
  cases v with
  | centre => exact .head _
  | a i => exact .tail _ (List.mem_map.mpr ⟨(i,.first),
      mem_countingPair.mpr ⟨mem_indices i, Position.listing.full _⟩, rfl⟩)
  | b i => exact .tail _ (List.mem_map.mpr ⟨(i,.middle),
      mem_countingPair.mpr ⟨mem_indices i, Position.listing.full _⟩, rfl⟩)
  | leaf i => exact .tail _ (List.mem_map.mpr ⟨(i,.last),
      mem_countingPair.mpr ⟨mem_indices i, Position.listing.full _⟩, rfl⟩)

theorem vertices_nodup (m : Nat) : (vertices m).Nodup := by
  rw [vertices, List.nodup_cons]
  constructor
  · intro hm
    obtain ⟨⟨j,s⟩, _, he⟩ := List.mem_map.mp hm
    cases s <;> cases he
  · apply nodup_map_on _ (nodup_countingPair (nodup_indices m) Position.listing.nodup)
    intro ⟨i,p⟩ _ ⟨j,q⟩ _ he
    cases p <;> cases q <;> cases he <;> rfl

def VertexSet (m : Nat) := Vertex m → Prop

def IndependentSet (S : VertexSet m) : Prop := ∀ u v, S u → S v → ¬ Edge u v

noncomputable def vertexCard (S : VertexSet m) : Nat := count (vertices m) S

theorem rank_vertexCard (A : Config m) : vertexCard A.Has = A.rank := by
  have ho : indicator (A.Has .centre) = A.centre.toNat := by
    classical
    cases hc : A.centre <;> simp [Has, hc, Bool.toNat, indicator]
  unfold vertexCard count vertices Config.rank
  rw [total_cons, total_map, total_countingPair, ho]
  apply congrArg (fun x => A.centre.toNat + x)
  apply total_congr_on
  intro i _
  classical
  cases h : A.arm i <;> simp [Position.listing, armVertex, Has, h, Arm.hasA, Arm.hasLeaf, Arm.size, indicator]

noncomputable def encode (S : VertexSet m) : Config m := by
  classical exact ofSet S

theorem encode_has (S : VertexSet m) (hS : IndependentSet S) (v : Vertex m) :
    (encode S).Has v ↔ S v := by
  classical exact has_ofSet S hS v

theorem encode_independent (S : VertexSet m) (hS : IndependentSet S) : (encode S).Independent :=
  (independent_iff_edge _).mpr (fun u v hu hv =>
    hS u v ((encode_has S hS u).mp hu) ((encode_has S hS v).mp hv))

theorem encode_rank (S : VertexSet m) (hS : IndependentSet S) : (encode S).rank = vertexCard S := by
  rw [← rank_vertexCard]
  exact count_congr (fun v _ => encode_has S hS v)

theorem has_injective {A B : Config m} (h : ∀ v, A.Has v ↔ B.Has v) : A = B := by
  have hc := h .centre
  change (A.centre = true ↔ B.centre = true) at hc
  have hcentre : A.centre = B.centre := by
    cases ha : A.centre <;> cases hb : B.centre <;> simp [ha, hb] at hc ⊢
  apply eq_of_centre_arm hcentre
  intro i
  have ha := h (.a i)
  have hb := h (.b i)
  have hl := h (.leaf i)
  cases hA : A.arm i <;> cases hB : B.arm i <;>
    simp [Has, hA, hB, Arm.hasA, Arm.hasLeaf] at ha hb hl ⊢

noncomputable def vertexStar (r : Nat) (v : Vertex m) : List (VertexSet m) :=
  (star r v).map Has

theorem vertexStar_nodup (r : Nat) (v : Vertex m) : (vertexStar r v).Nodup :=
  nodup_map_on _ (star_nodup r v) (fun _ _ _ _ h => has_injective (fun i =>
    Iff.of_eq (congrArg (fun f => f i) h)))

theorem vertexStar_mem (r : Nat) (v : Vertex m) (S : VertexSet m) :
    S ∈ vertexStar r v ↔ IndependentSet S ∧ vertexCard S = r ∧ S v := by
  constructor
  · intro h
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp h
    obtain ⟨hi, hr, hv⟩ := star_mem.mp hA
    exact ⟨(independent_iff_edge _).mp hi, (rank_vertexCard A).trans hr, hv⟩
  · rintro ⟨hS, hcard, hv⟩
    have hmem : encode S ∈ star r v := star_mem.mpr
      ⟨encode_independent S hS, (encode_rank S hS).trans hcard, (encode_has S hS v).mpr hv⟩
    exact List.mem_map.mpr ⟨encode S, hmem, funext (fun u => propext (encode_has S hS u))⟩

/-- The graph statement, formulated with actual subsets of the declared vertex set. -/
theorem graph_holroydTalbot {m r : Nat} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hbound : r ≤ (m+1)/2) (F : List (VertexSet m)) (hF : F.Nodup)
    (hind : ∀ A ∈ F, IndependentSet A ∧ vertexCard A = r)
    (hinter : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ∃ v, A v ∧ B v) (j : Fin m) :
    F.length ≤ (vertexStar r (.leaf j)).length := by
  let G := F.map encode
  have hG : G.Nodup := nodup_map_on encode hF (fun A hA B hB he => funext (fun v => propext <|
    (encode_has A (hind A hA).1 v).symm.trans ((he ▸ encode_has B (hind B hB).1 v))))
  have hbase := holroydTalbot hm hr hbound G hG (by
    intro A hA
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hA
    exact ⟨encode_independent S (hind S hS).1, (encode_rank S (hind S hS).1).trans (hind S hS).2⟩) (by
    intro A hA B hB he
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hA
    obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hB
    obtain ⟨v, hSv, hTv⟩ := hinter S hS T hT (fun h => he (congrArg encode h))
    exact ⟨v, (encode_has S (hind S hS).1 v).mpr hSv, (encode_has T (hind T hT).1 v).mpr hTv⟩) j
  simpa only [G, List.length_map, vertexStar] using hbase

def MaximalIndependent (A : Config m) : Prop :=
  A.Independent ∧ ∀ v, ¬ A.Has v → ∃ u, A.Has u ∧ Edge u v

theorem maximal_arm_nonempty {A : Config m} (h : MaximalIndependent A) (i : Fin m) :
    A.arm i ≠ .empty := by
  intro he
  obtain ⟨u, hu, huv⟩ := h.2 (.leaf i) (by simp [Has, he, Arm.hasLeaf])
  cases u <;> simp only [Edge] at huv
  subst_vars
  simp [Has, he] at hu

theorem maximal_rank_lower {A : Config m} (h : MaximalIndependent A) : m+1 ≤ A.rank := by
  have ho : total (indices m) (fun _ => 1) = m := (total_one _).trans (length_indices m)
  have hnonempty (i : Fin m) : 1 ≤ (A.arm i).size := by
    have hn := maximal_arm_nonempty h i
    cases he : A.arm i <;> simp [he, Arm.size] at hn ⊢
  by_cases hc : A.centre = true
  · have hall := total_mono (xs := indices m) (fun i _ => hnonempty i)
    rw [ho] at hall
    unfold rank
    rw [hc]
    change m+1 ≤ 1 + _
    omega
  · obtain ⟨u, hu, huv⟩ := h.2 .centre hc
    cases u <;> simp only [Edge] at huv
    rename_i i
    have hends : A.arm i = .ends := by
      cases ha : A.arm i <;> simp [Has, ha, Arm.hasA] at hu ⊢
      obtain ⟨w, hw, hwv⟩ := h.2 (.leaf i) (by simp [Has, ha, Arm.hasLeaf])
      cases w <;> simp only [Edge] at hwv
      subst_vars
      simp [Has, ha] at hw
    have ht := total_mono (xs := indices m) (f := fun j => 1 + indicator (j = i))
      (g := fun j => (A.arm j).size) (fun j _ => by
        classical
        by_cases he : j = i
        · subst j; simp [hends, Arm.size, indicator]
        · simpa [he, indicator] using hnonempty j)
    rw [total_add, ho] at ht
    have hOne := count_once (nodup_indices m) (mem_indices i)
    change total (indices m) (fun j => indicator (j = i)) = 1 at hOne
    rw [hOne] at ht
    unfold rank
    omega

theorem minimum_maximal_independent_rank (m : Nat) :
    (∀ A : Config m, MaximalIndependent A → m+1 ≤ A.rank) ∧
    ∃ A : Config m, MaximalIndependent A ∧ A.rank = m+1 := by
  refine ⟨fun _ h => maximal_rank_lower h, ⟨⟨true, fun _ => .b⟩, ⟨?_, ?_⟩, ?_⟩⟩
  · intro _ _
    exact id
  · intro v hv
    cases v with
    | centre => exact False.elim (hv rfl)
    | a i => exact ⟨.centre, rfl, trivial⟩
    | b i => exact False.elim (hv rfl)
    | leaf i => exact ⟨.b i, rfl, rfl⟩
  · change 1 + total (indices m) (fun _ => 1) = m+1
    rw [total_one, length_indices]
    omega

end Spider
