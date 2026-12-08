import Spider.Graph

open Spider

#print axioms Spider.Config.independent_iff_edge
#print axioms Spider.rank_vertexCard
#print axioms Spider.normalize
#print axioms Spider.endpoint_intersection
#print axioms Spider.Circle.count_intervals
#print axioms Spider.Circle.paired_template_bound
#print axioms Spider.sample_bound
#print axioms Spider.paired_layer_bound
#print axioms Spider.orbit_rooted_star
#print axioms Spider.orbit_unrooted_star
#print axioms Spider.endpoint_family_bound
#print axioms Spider.vertexStar_mem
#print axioms Spider.vertexStar_nodup
#print axioms Spider.leaf_star_maximum
#print axioms Spider.graph_holroydTalbot
#print axioms Spider.minimum_maximal_independent_rank

example (v : Vertex 1) : (star 1 v).length ≤ (star 1 (.leaf (0 : Fin 1))).length :=
  leaf_star_maximum (by decide) (by decide) (by decide) v 0

example {r : Nat} (hr : 1 ≤ r) (v : Vertex (2*r-1)) (j : Fin (2*r-1)) :
    (star r v).length ≤ (star r (.leaf j)).length :=
  leaf_star_maximum (by omega) hr (by omega) v j

example {r : Nat} (hr : 1 ≤ r) (v : Vertex (2*r)) (j : Fin (2*r)) :
    (star r v).length ≤ (star r (.leaf j)).length :=
  leaf_star_maximum (by omega) hr (by omega) v j
