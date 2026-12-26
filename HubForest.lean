module

public import ThreeHub

/-!
# Tuza's inequality for hub sets that peel off one by one

For every finite simple graph `G` with a set `S` of at least two vertices that meets every triangle
and can be peeled as described below, `tau G ≤ 2 * nu G` (`hubPeel_thm`).  Two readings of the
hypothesis are given.

* **Leaf-Peel Theorem** (`leaf_peel_thm`).  Three vertices `w`, `j`, `r` meet every triangle, `w` is
  not adjacent to `r`, and no edge of `G` outside `{j, r}` has both ends adjacent to both `w` and
  `r` (`LeafPeel G w j r`).  The hub edge `w j` is allowed, and the layers of `w` and `j` may share
  edges: `w` may lie in a 4-clique `w j x y` with `x, y` outside the hub set.
* **Forest Theorem** (`forest_hub_thm`).  Any number of hubs: form the *hub graph* `hubGraph G S`
  (`hubGraphOn G S S`), a graph on `V` in which two hubs are adjacent when `G` has the edge between
  them or when an edge of `G` outside `S` has both ends adjacent to both (vertices outside `S` are
  isolated).  If it has no cycle (`SimpleGraph.IsAcyclic`), then `tau G ≤ 2 * nu G`.  Every such
  graph is `K₅`-free (`K5_free_of_forest_hubs_thm`).

The Leaf-Peel Theorem is the case of three hubs `w`, `j`, `r` in which the hub graph has no edge
between `w` and `r`; it is derived directly, without the leaf lemma.  Neither theorem needs the hubs
to be independent, so both cover graphs with no independent set meeting every triangle (a graph with
a 4-clique `w j x y` has none), which the results for independent hub sets do not.

## The elimination order (`HubPeel`)

`HubPeel G S` is defined inductively.  Either `S = {a, b}` and the two hubs meet every triangle
(the Two-Hub Theorem); or `S = insert w S'`, the hub `w` is peeled, every triangle meets `w` or a hub
of `S'`, some partner `j ∈ S'` is named, and

* no hub `s` of `S'` other than `j` is adjacent to `w`;
* no edge `x y` of `G` with `x, y ∉ insert w S'` has both ends adjacent to `w` and to a hub `s` of
  `S'` other than `j`;
* `N` is a largest matching of the *layer* of `w`: the edges of `G` with both ends adjacent to `w`
  and outside `insert w S'` (`layerEdges`, size `lam`);
* `HubPeel (lpPeeled G w N) S'`, where `lpPeeled G w N` is `G` without the edges of `N` and without
  the spokes from `w` to the ends of `N`.

When the hub graph `hubGraph G S` has no cycle, the hub set has an elimination order
(`hubPeel_of_isAcyclic`): a graph without cycles has a hub with at most one neighbour among the
hubs (`SimpleGraph.IsAcyclic.exists_adj_subsingleton`), which is peeled first, and the hub graph of
the hubs left, in the peeled graph, is a subgraph of the original one.

## The construction at a step

Let `G'` be the peeled graph and `X'` its cover, of size at most `2 * (k - |N|)` when the packings
of `G` have at most `k` members: the triangles `{w} ∪ e`, `e ∈ N`, together with any packing of `G'`,
form a packing of `G` (`lpPeeled_isTrianglePacking`), since every edge of such a triangle is deleted.
After the step every triangle of `G'` meets a hub of `S'` (`lpPeeled_meets`): a triangle `{w, x, y}`
of `G'` would have `x, y` outside the hub set and off `N`, so that `s(x, y)` could be added to `N`.

The triangles of `G` that are not triangles of `G'` are met as follows (`coverMeets`).  Put

* `D` = the edges `e` of `N` whose ends are adjacent to `j` and neither of whose spokes from `j`
  lies in `X'` (`dEdges`): the triangle `{j} ∪ e` is not met by `X'`;
* call `x` *bound* when every vertex adjacent to `x` and to `w`, outside the hub set, is an end of
  `N` (`Bound`); every edge of `N` has a bound end (`exists_bound_end`), or the two other ends would
  enlarge `N`;
* `O` = one bound end of each edge of `D` (`pickBound`, at most one end per edge of `N`);
* `Y` = the spokes `j x`, `x ∈ O`, when `w` and `j` are adjacent, and `D` otherwise.

The cover is `X'`, the spokes `w x` from `w` to the ends of `N` outside `O`, and `Y`.

* A triangle through an edge of `N` has a kept spoke: two ends of one edge of `N` are never both in
  `O`.
* A triangle `{w, z, p}` with `z ∈ O` (its spoke is dropped): if `p = j`, the spoke `j z` lies in
  `Y`; `p` is no other hub, since `w` is adjacent to no hub but `j`; otherwise `p` is an end of `N`
  (`z` is bound), and either its spoke is kept, or `p ∈ O` as well: then the edge `z p` is not in
  `N` (two dropped ends), both `j z` and `j p` are outside `X'`, and `{j, z, p}` is a triangle of
  `G'` met by `X'` through its edge `z p`, which lies in `X'`.
* A triangle `{j, x, y}` through an edge of `N` that `X'` does not meet through a spoke: the edge
  lies in `D`, and is met by itself (no hub edge) or by the spoke `j x` or `j y` (hub edge).  A
  triangle `{r, x, y}` through an edge of `N` with a third vertex `r` in `S'` other than `j` cannot
  exist.

The cover has at most `|X'| + 2 * |N| ≤ 2 * k` edges (`hubPeel_cover_le`).

The construction at a step is the *leaf rule* of Lemma 5.1 of V. Jandhyala, *Tuza's conjecture for
graphs with an independent set meeting every triangle* (Hexagon `hexagon:2612.03499v1`): the
matching `N`, the set `D`, the choice `O` of one end per edge of `D`, the existence of such an end
and the bound `2 * |N|` are his.  There the hub is deleted together with the edges of `N`, in a
framework whose standing hypothesis is an independent hub set (every triangle has exactly one
hub); here it stays, which adds the case of the hub edge `w j` (`Y`) and needs the two hypotheses
that exclude the triangles through the other hubs.  For an
independent hub set the hub graph is the *overlap graph* of that preprint, and the Forest Theorem
is its Theorem 1.5.  Nothing is imported from its formalisation.

This is an instance of the problem, not the problem: nothing here proves Tuza's inequality for
K₅-free graphs in general, nor for all graphs with three vertices meeting every triangle.
-/

@[expose] public section

namespace Book167

open Classical SimpleGraph Relation Sum

universe u v

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Layers and their largest matchings -/

/-- The layer of `w` off `S`: the edges of `G` whose ends are adjacent to `w` and outside `S`. -/
noncomputable def layerEdges (G : SimpleGraph V) (w : V) (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∀ x ∈ e, G.Adj w x ∧ x ∉ S)

theorem layerEdges_subset {G : SimpleGraph V} {w : V} {S : Finset V} : layerEdges G w S ⊆ G.edgeFinset :=
  Finset.filter_subset _ _

theorem mem_layerEdges {G : SimpleGraph V} {w : V} {S : Finset V} {e : Sym2 V} :
    e ∈ layerEdges G w S ↔ (e ∈ G.edgeFinset ∧ ∀ x ∈ e, G.Adj w x ∧ x ∉ S) := Finset.mem_filter

/-- The largest size of a matching among the edges of the layer of `w` off `S`. -/
noncomputable def lam (G : SimpleGraph V) (w : V) (S : Finset V) : ℕ :=
  sSup {n | ∃ M : Finset (Sym2 V), IsMatchingEdges M ∧ M ⊆ layerEdges G w S ∧ M.card = n}

theorem lam_bdd (G : SimpleGraph V) (w : V) (S : Finset V) :
    ∃ c, ∀ a ∈ {n | ∃ M : Finset (Sym2 V), IsMatchingEdges M ∧ M ⊆ layerEdges G w S ∧ M.card = n},
      a ≤ c := by
  refine ⟨(layerEdges G w S).card, fun n hn => ?_⟩
  obtain ⟨M, -, hsub, rfl⟩ := hn
  exact Finset.card_le_card hsub

theorem lam_spec (G : SimpleGraph V) (w : V) (S : Finset V) :
    ∃ M : Finset (Sym2 V), IsMatchingEdges M ∧ M ⊆ layerEdges G w S ∧ M.card = lam G w S := by
  have hne : {n | ∃ M : Finset (Sym2 V), IsMatchingEdges M ∧ M ⊆ layerEdges G w S ∧ M.card = n}.Nonempty :=
    ⟨0, ∅, isMatchingEdges_empty, by simp, by simp⟩
  exact Nat.sSup_mem hne (lam_bdd G w S)

theorem lam_le {G : SimpleGraph V} {w : V} {S : Finset V} {M : Finset (Sym2 V)} (hM : IsMatchingEdges M)
    (hsub : M ⊆ layerEdges G w S) : M.card ≤ lam G w S := by
  rw [lam, Nat.sSup_def (lam_bdd G w S)]
  have hmem : M.card ∈ {n | ∃ M : Finset (Sym2 V), IsMatchingEdges M ∧ M ⊆ layerEdges G w S ∧ M.card = n} :=
    ⟨M, hM, hsub, rfl⟩
  exact Nat.find_spec (lam_bdd G w S) M.card hmem

/-- An end of a matching inside the layer is adjacent to `w` and outside `S`. -/
theorem adj_of_mem_ends {G : SimpleGraph V} {w : V} {S : Finset V} {N : Finset (Sym2 V)}
    (hsub : N ⊆ layerEdges G w S) {x : V} (hx : x ∈ ends N) : G.Adj w x ∧ x ∉ S := by
  obtain ⟨e, he, hxe⟩ := mem_ends.mp hx
  exact (mem_layerEdges.mp (hsub he)).2 x hxe

theorem ne_w_of_mem_ends {G : SimpleGraph V} {w : V} {S : Finset V} {N : Finset (Sym2 V)}
    (hsub : N ⊆ layerEdges G w S) {x : V} (hx : x ∈ ends N) : x ≠ w :=
  (G.ne_of_adj (adj_of_mem_ends hsub hx).1).symm

omit [Fintype V] in
theorem ends_insert {f : Sym2 V} {R : Finset (Sym2 V)} : ends (insert f R) = f.toFinset ∪ ends R :=
  Finset.biUnion_insert

/-! ## The peeled graph -/

/-- The deleted edges: those of `N`, and the spokes from `w` to the ends of `N`. -/
def lpDeleted (w : V) (N : Finset (Sym2 V)) : Set (Sym2 V) := {e | e ∈ N ∨ ∃ x ∈ ends N, e = s(w, x)}

omit [Fintype V] in
theorem mem_lpDeleted {w : V} {N : Finset (Sym2 V)} {e : Sym2 V} :
    e ∈ lpDeleted w N ↔ (e ∈ N ∨ ∃ x ∈ ends N, e = s(w, x)) := Iff.rfl

/-- `G` without the edges of `lpDeleted w N`. -/
def lpPeeled (G : SimpleGraph V) (w : V) (N : Finset (Sym2 V)) : SimpleGraph V :=
  G.deleteEdges (lpDeleted w N)

omit [Fintype V] in
theorem lpPeeled_le (G : SimpleGraph V) (w : V) (N : Finset (Sym2 V)) : lpPeeled G w N ≤ G := by
  unfold lpPeeled
  exact SimpleGraph.deleteEdges_le _

omit [Fintype V] in
theorem lpPeeled_adj {G : SimpleGraph V} {w : V} {N : Finset (Sym2 V)} {a b : V} :
    (lpPeeled G w N).Adj a b ↔ (G.Adj a b ∧ s(a, b) ∉ lpDeleted w N) := by
  unfold lpPeeled
  exact SimpleGraph.deleteEdges_adj

omit [Fintype V] in
/-- A triangle of the peeled graph is a triangle of `G`. -/
theorem isTriangle_lpPeeled {G : SimpleGraph V} {w : V} {N : Finset (Sym2 V)} {t : Finset V}
    (ht : IsTriangle (lpPeeled G w N) t) : IsTriangle G t :=
  ⟨ht.1, fun x hx y hy hxy => (lpPeeled_adj.mp (ht.2 x hx y hy hxy)).1⟩

omit [Fintype V] in
/-- No edge of a triangle of the peeled graph is deleted. -/
theorem not_deleted_of_lpPeeled {G : SimpleGraph V} {w : V} {N : Finset (Sym2 V)} {t : Finset V}
    (ht : IsTriangle (lpPeeled G w N) t) {x y : V} (hx : x ∈ t) (hy : y ∈ t) (hxy : x ≠ y) :
    s(x, y) ∉ lpDeleted w N :=
  (lpPeeled_adj.mp (ht.2 x hx y hy hxy)).2

omit [Fintype V] in
/-- Every edge of the triangle `{w} ∪ e`, `e ∈ N`, is deleted. -/
theorem lpDeleted_of_hubTriple {w : V} {N : Finset (Sym2 V)}
    {e : Sym2 V} (he : e ∈ N) {p q : V} (hp : p ∈ hubTriple w e) (hq : q ∈ hubTriple w e)
    (hpq : p ≠ q) : s(p, q) ∈ lpDeleted w N := by
  simp only [hubTriple, Finset.mem_insert, Sym2.mem_toFinset] at hp hq
  rcases hp with rfl | hp
  · rcases hq with rfl | hq
    · exact absurd rfl hpq
    · exact mem_lpDeleted.mpr (Or.inr ⟨q, mem_of_mem_edge he hq, rfl⟩)
  · rcases hq with rfl | hq
    · exact mem_lpDeleted.mpr (Or.inr ⟨p, mem_of_mem_edge he hp, Sym2.eq_swap⟩)
    · have hpq' : s(p, q) ∈ N := by rw [eq_of_mem_mem hp hq hpq]; exact he
      exact mem_lpDeleted.mpr (Or.inl hpq')

/-- **A packing of the peeled graph, with the triangles `{w} ∪ e`, `e ∈ N`, is a packing of `G` of
size `|T| + |N|`.** -/
theorem lpPeeled_isTrianglePacking {G : SimpleGraph V} {w : V} {S : Finset V} {N : Finset (Sym2 V)}
    (hN : IsMatchingEdges N) (hsub : N ⊆ layerEdges G w S) {T : Finset (Finset V)}
    (hT : (lpPeeled G w N).IsTrianglePacking T) :
    G.IsTrianglePacking (T ∪ N.image (hubTriple w)) ∧
      (T ∪ N.image (hubTriple w)).card = T.card + N.card := by
  have hnot : ∀ e ∈ N, ∀ x ∈ e, x ≠ w := fun e he x hx =>
    ne_w_of_mem_ends hsub (mem_of_mem_edge he hx)
  have hcl : ∀ e ∈ N, G.IsNClique 3 (hubTriple w e) := fun e he =>
    isNClique_hubTriple (layerEdges_subset (hsub he)) (fun x hx => (adj_of_mem_ends hsub (mem_of_mem_edge he hx)).1)
  have hdisj : Disjoint T (N.image (hubTriple w)) := by
    rw [Finset.disjoint_left]
    intro t ht ht'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht'
    obtain ⟨a, b, rfl, hab⟩ := exists_endpoints (layerEdges_subset (hsub he))
    have ha : a ∈ hubTriple w s(a, b) := Finset.mem_insert_of_mem (Sym2.mem_toFinset.mpr mem_l)
    have hb : b ∈ hubTriple w s(a, b) := Finset.mem_insert_of_mem (Sym2.mem_toFinset.mpr mem_r)
    have hdel : s(a, b) ∈ lpDeleted w N := lpDeleted_of_hubTriple he ha hb hab
    exact not_deleted_of_lpPeeled (isTriangle_of_isNClique (hT.1 _ ht)) ha hb hab hdel
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · exact (hT.1 t ht).mono (lpPeeled_le G w N)
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht
      exact hcl e he
  · intro s hs t ht hne
    rcases Finset.mem_union.mp hs with hs | hs
    · rcases Finset.mem_union.mp ht with ht | ht
      · exact hT.2 (Finset.mem_coe.mpr hs) (Finset.mem_coe.mpr ht) hne
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht
        have hst : IsTriangle (lpPeeled G w N) s := isTriangle_of_isNClique (hT.1 s hs)
        refine Finset.card_le_one.mpr fun p hp q hq => ?_
        by_contra hpq
        exact absurd (lpDeleted_of_hubTriple he (Finset.mem_inter.mp hp).2 (Finset.mem_inter.mp hq).2 hpq)
          (not_deleted_of_lpPeeled hst (Finset.mem_inter.mp hp).1 (Finset.mem_inter.mp hq).1 hpq)
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
      rcases Finset.mem_union.mp ht with ht | ht
      · have htt : IsTriangle (lpPeeled G w N) t := isTriangle_of_isNClique (hT.1 t ht)
        refine Finset.card_le_one.mpr fun p hp q hq => ?_
        by_contra hpq
        exact absurd (lpDeleted_of_hubTriple he (Finset.mem_inter.mp hp).1 (Finset.mem_inter.mp hq).1 hpq)
          (not_deleted_of_lpPeeled htt (Finset.mem_inter.mp hp).2 (Finset.mem_inter.mp hq).2 hpq)
      · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ht
        exact hubTriple_inter_same hN w he hf (fun h => hne (by rw [h])) (hnot e he) (hnot f hf)
  · rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn]
    exact fun e he e' he' hEq => hubTriple_inj w (hnot e he) (hnot e' he') hEq

/-- **After a step, every triangle of the peeled graph meets a hub of `S`.**  A triangle `{w, x, y}`
of the peeled graph has `x, y` outside `insert w S` and off the ends of `N`, and its edge `x y` is not
in `N`: it could be added to `N`. -/
theorem lpPeeled_meets {G : SimpleGraph V} {w : V} {S : Finset V} {N : Finset (Sym2 V)}
    (hN : IsMatchingEdges N) (hsub : N ⊆ layerEdges G w (insert w S))
    (hmax : N.card = lam G w (insert w S))
    (hmeets : ∀ t, IsTriangle G t → w ∈ t ∨ ∃ s ∈ S, s ∈ t) {t : Finset V}
    (ht : IsTriangle (lpPeeled G w N) t) : ∃ s ∈ S, s ∈ t := by
  rcases hmeets t (isTriangle_lpPeeled ht) with hw' | h
  · obtain ⟨x, y, hxy, hwx, hwy, rfl⟩ := exists_pair_of_mem_triangle ht hw'
    have hxm : x ∈ ({w, x, y} : Finset V) := by simp
    have hym : y ∈ ({w, x, y} : Finset V) := by simp
    have hwm : w ∈ ({w, x, y} : Finset V) := by simp
    have hGwx : G.Adj w x := (lpPeeled_adj.mp (ht.2 w hwm x hxm hwx)).1
    have hGwy : G.Adj w y := (lpPeeled_adj.mp (ht.2 w hwm y hym hwy)).1
    have hGxy : G.Adj x y := (lpPeeled_adj.mp (ht.2 x hxm y hym hxy)).1
    by_cases hxS : x ∈ S
    · exact ⟨x, hxS, by simp⟩
    by_cases hyS : y ∈ S
    · exact ⟨y, hyS, by simp⟩
    have hxi : x ∉ insert w S := by
      intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact hwx h.symm
      · exact hxS h
    have hyi : y ∉ insert w S := by
      intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact hwy h.symm
      · exact hyS h
    have he : s(x, y) ∈ layerEdges G w (insert w S) :=
      mem_layerEdges.mpr ⟨adj_edge_mem (G := G) hGxy, fun z hz => by
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact ⟨hGwx, hxi⟩
        · exact ⟨hGwy, hyi⟩⟩
    have hnotN : s(x, y) ∉ N := fun hn =>
      not_deleted_of_lpPeeled ht hxm hym hxy (mem_lpDeleted.mpr (Or.inl hn))
    have hxN : x ∉ ends N := fun hn =>
      not_deleted_of_lpPeeled ht hwm hxm hwx (mem_lpDeleted.mpr (Or.inr ⟨x, hn, rfl⟩))
    have hyN : y ∉ ends N := fun hn =>
      not_deleted_of_lpPeeled ht hwm hym hwy (mem_lpDeleted.mpr (Or.inr ⟨y, hn, rfl⟩))
    have hM : IsMatchingEdges (insert s(x, y) N) :=
      isMatchingEdges_insert' hN (fun z hz => by
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact hxN
        · exact hyN)
    have hsubM : insert s(x, y) N ⊆ layerEdges G w (insert w S) := Finset.insert_subset he hsub
    have := lam_le hM hsubM
    rw [Finset.card_insert_of_notMem hnotN, hmax] at this
    omega
  · exact h

/-! ## The elimination order -/

/-- An elimination order of the hub set `S`: either two hubs meeting every triangle, or a hub `w`
that is peeled with a partner `j`, as described in the module overview. -/
inductive HubPeel : SimpleGraph V → Finset V → Prop
  | base (G : SimpleGraph V) {a b : V} (hab : a ≠ b) (meets : ∀ t, IsTriangle G t → a ∈ t ∨ b ∈ t) :
      HubPeel G {a, b}
  | step (G : SimpleGraph V) (w j : V) (S : Finset V) (hw : w ∉ S) (hj : j ∈ S)
      (meets : ∀ t, IsTriangle G t → w ∈ t ∨ ∃ s ∈ S, s ∈ t)
      (noShared : ∀ s ∈ S, s ≠ j → ∀ ⦃x y : V⦄, G.Adj x y → G.Adj w x → G.Adj w y →
          x ∉ insert w S → y ∉ insert w S → ¬ (G.Adj s x ∧ G.Adj s y))
      (noHub : ∀ s ∈ S, s ≠ j → ¬ G.Adj w s)
      (N : Finset (Sym2 V)) (hN : IsMatchingEdges N) (hsub : N ⊆ layerEdges G w (insert w S))
      (hmax : N.card = lam G w (insert w S)) (rest : HubPeel (lpPeeled G w N) S) :
      HubPeel G (insert w S)

/-! ## The cover at a step -/

omit [Fintype V] [DecidableEq V] in
/-- Both endpoints of `s(a, b)` lie in the triangle `t`. -/
theorem edgeIn_of_mem {a b : V} {t : Finset V} (ha : a ∈ t) (hb : b ∈ t) : EdgeIn s(a, b) t := by
  intro v hv
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact ha
  · exact hb

omit [Fintype V] [DecidableEq V] in
/-- An edge lying in `t` lies in every superset of `t`. -/
theorem edgeIn_mono {e : Sym2 V} {t t' : Finset V} (h : EdgeIn e t) (hsub : ∀ v ∈ t, v ∈ t') :
    EdgeIn e t' := fun v hv => hsub v (h v hv)

/-- The `j`-edges of the step: the edges `e` of `N` whose ends are adjacent to `j` and neither of
whose spokes from `j` lies in `X'`. -/
noncomputable def dEdges (G : SimpleGraph V) (j : V) (N X' : Finset (Sym2 V)) : Finset (Sym2 V) :=
  N.filter (fun e => (∀ x ∈ e, G.Adj j x) ∧ ∀ x ∈ e, s(j, x) ∉ X')

theorem mem_dEdges {G : SimpleGraph V} {j : V} {N X' : Finset (Sym2 V)} {e : Sym2 V} :
    e ∈ dEdges G j N X' ↔
      (e ∈ N ∧ (∀ x ∈ e, G.Adj j x) ∧ ∀ x ∈ e, s(j, x) ∉ X') := Finset.mem_filter

/-- `x` is bound: every vertex adjacent to `x` and to `w`, outside the hub set `insert w S`, is an
end of `N`. -/
def Bound (G : SimpleGraph V) (w : V) (S : Finset V) (N : Finset (Sym2 V)) (x : V) : Prop :=
  ∀ z : V, G.Adj x z → G.Adj w z → z ∉ insert w S → z ∈ ends N

/-- **Every edge of `N` has a bound end.**  Otherwise the two ends have vertices `p`, `q` outside the
hub set and off `N`; they are different, since `{a, b, p}` would be a triangle avoiding every hub,
and the two new edges enlarge `N`. -/
theorem exists_bound_end {G : SimpleGraph V} {w : V} {S : Finset V} {N : Finset (Sym2 V)}
    (hmeets : ∀ t, IsTriangle G t → w ∈ t ∨ ∃ s ∈ S, s ∈ t)
    (hN : IsMatchingEdges N) (hsub : N ⊆ layerEdges G w (insert w S))
    (hmax : N.card = lam G w (insert w S)) {e : Sym2 V} (he : e ∈ N) :
    ∃ x ∈ e, Bound G w S N x := by
  by_contra hcon
  have hex : ∀ x ∈ e, ∃ z, G.Adj x z ∧ G.Adj w z ∧ z ∉ insert w S ∧ z ∉ ends N := by
    intro x hx
    by_contra hc
    apply hcon
    refine ⟨x, hx, ?_⟩
    intro z h1 h2 h3
    by_contra h4
    exact hc ⟨z, h1, h2, h3, h4⟩
  obtain ⟨a, b, rfl, hab⟩ := exists_endpoints (layerEdges_subset (hsub he))
  obtain ⟨p, hap, hwp, hpS, hpN⟩ := hex a mem_l
  obtain ⟨q, hbq, hwq, hqS, hqN⟩ := hex b mem_r
  have hla : G.Adj w a ∧ a ∉ insert w S := (mem_layerEdges.mp (hsub he)).2 a mem_l
  have hlb : G.Adj w b ∧ b ∉ insert w S := (mem_layerEdges.mp (hsub he)).2 b mem_r
  have hpa : p ≠ a := (G.ne_of_adj hap).symm
  have hpb : p ≠ b := fun h => hpN (by rw [h]; exact mem_of_mem_edge he mem_r)
  have hpq : p ≠ q := by
    intro h
    rw [← h] at hbq
    have hab' : G.Adj a b :=
      (SimpleGraph.mem_edgeSet G).mp ((SimpleGraph.mem_edgeFinset (G := G)).mp (layerEdges_subset (hsub he)))
    have htri : IsTriangle G {a, b, p} :=
      isTriangle_of_isNClique (isNClique_triple hab' hap hbq hab hpa.symm hpb.symm)
    rcases hmeets {a, b, p} htri with h | ⟨s, hs, hst⟩
    · have hw : w ∉ ({a, b, p} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (hc | hc | hc)
        · exact hla.2 (by simp only [Finset.mem_insert]; exact Or.inl hc.symm)
        · exact hlb.2 (by simp only [Finset.mem_insert]; exact Or.inl hc.symm)
        · exact hpS (by simp only [Finset.mem_insert]; exact Or.inl hc.symm)
      exact hw h
    · have hs' : s ∉ ({a, b, p} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (hc | hc | hc)
        · exact hla.2 (Finset.mem_insert_of_mem (hc ▸ hs))
        · exact hlb.2 (Finset.mem_insert_of_mem (hc ▸ hs))
        · exact hpS (Finset.mem_insert_of_mem (hc ▸ hs))
      exact hs' hst
  have haE : a ∉ ends (N.erase s(a, b)) := by
    intro hn
    obtain ⟨e', he', hae'⟩ := mem_ends.mp hn
    have hne' : e' ≠ s(a, b) := (Finset.mem_erase.mp he').1
    exact hne' (eq_of_mem_ends hN ((Finset.erase_subset s(a, b) N) he') he hae' mem_l)
  have hbE : b ∉ ends (N.erase s(a, b)) := by
    intro hn
    obtain ⟨e', he', hbe'⟩ := mem_ends.mp hn
    have hne' : e' ≠ s(a, b) := (Finset.mem_erase.mp he').1
    exact hne' (eq_of_mem_ends hN ((Finset.erase_subset s(a, b) N) he') he hbe' mem_r)
  have hpE : p ∉ ends (N.erase s(a, b)) := fun hn => hpN (ends_mono (Finset.erase_subset s(a, b) N) hn)
  have hqE : q ∉ ends (N.erase s(a, b)) := fun hn => hqN (ends_mono (Finset.erase_subset s(a, b) N) hn)
  have hpq' : p ∉ s(b, q) := by
    intro hc
    rcases Sym2.mem_iff.mp hc with hc | hc
    · exact hpb hc
    · exact hpq hc
  have hM1 : IsMatchingEdges (insert s(b, q) (N.erase s(a, b))) :=
    isMatchingEdges_insert' (isMatchingEdges_subset (Finset.erase_subset s(a, b) N) hN) (fun z hz => by
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact hbE
      · exact hqE)
  have hM2 : IsMatchingEdges (insert s(a, p) (insert s(b, q) (N.erase s(a, b)))) :=
    isMatchingEdges_insert' hM1 (fun z hz => by
      rw [ends_insert]
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · intro hc
        rcases Finset.mem_union.mp hc with hc | hc
        · rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hc) with hc | hc
          · exact hab hc
          · exact hqN (by rw [← hc]; exact mem_of_mem_edge he mem_l)
        · exact haE hc
      · intro hc
        rcases Finset.mem_union.mp hc with hc | hc
        · exact hpq' (Sym2.mem_toFinset.mp hc)
        · exact hpE hc)
  have hsub1 : insert s(b, q) (N.erase s(a, b)) ⊆ layerEdges G w (insert w S) :=
    Finset.insert_subset (mem_layerEdges.mpr ⟨adj_edge_mem (G := G) hbq, fun z hz => by
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact ⟨hlb.1, hlb.2⟩
      · exact ⟨hwq, hqS⟩⟩) ((Finset.erase_subset s(a, b) N).trans hsub)
  have hsub2 : insert s(a, p) (insert s(b, q) (N.erase s(a, b))) ⊆ layerEdges G w (insert w S) :=
    Finset.insert_subset (mem_layerEdges.mpr ⟨adj_edge_mem (G := G) hap, fun z hz => by
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact ⟨hla.1, hla.2⟩
      · exact ⟨hwp, hpS⟩⟩) hsub1
  have hnb : s(b, q) ∉ N.erase s(a, b) := fun hn =>
    hqN (ends_mono (Finset.erase_subset s(a, b) N) (mem_of_mem_edge hn mem_r))
  have hna : s(a, p) ∉ insert s(b, q) (N.erase s(a, b)) := by
    intro hn
    rcases Finset.mem_insert.mp hn with hn | hn
    · rcases eq_swap_or_eq hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hab h1
      · exact hpb h2
    · exact haE (mem_of_mem_edge hn mem_l)
  have := lam_le hM2 hsub2
  rw [Finset.card_insert_of_notMem hna, Finset.card_insert_of_notMem hnb,
    Finset.card_erase_of_mem he, hmax] at this
  omega

/-- A bound end of `e`, when there is one. -/
noncomputable def pickBound (G : SimpleGraph V) (w : V) (S : Finset V) (N : Finset (Sym2 V))
    (e : Sym2 V) : V :=
  if h : ∃ x, x ∈ e ∧ Bound G w S N x then h.choose else e.out.1

theorem pickBound_spec {G : SimpleGraph V} {w : V} {S : Finset V} {N : Finset (Sym2 V)} {e : Sym2 V}
    (h : ∃ x ∈ e, Bound G w S N x) : pickBound G w S N e ∈ e ∧ Bound G w S N (pickBound G w S N e) := by
  unfold pickBound
  split
  · rename_i hex
    exact hex.choose_spec
  · rename_i hcon
    exact absurd h hcon

/-- No spoke from a hub of the current hub set, other than `w`, is deleted. -/
theorem not_lpDeleted_of_hub {G : SimpleGraph V} {w : V} {S : Finset V} {N : Finset (Sym2 V)}
    (hsub : N ⊆ layerEdges G w (insert w S)) {x : V} (hx : x ∈ insert w S) (hxw : x ≠ w) (z : V) :
    s(x, z) ∉ lpDeleted w N := by
  rw [mem_lpDeleted]
  rintro (h | ⟨y, hy, hy'⟩)
  · exact ((mem_layerEdges.mp (hsub h)).2 x mem_l).2 hx
  · rcases eq_swap_or_eq hy' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hxw h1
    · exact (adj_of_mem_ends hsub hy).2 (by rw [← h1]; exact hx)

omit [Fintype V] in
/-- No edge between two vertices different from `w` and outside `N` is deleted. -/
theorem not_lpDeleted_of_ne {w : V} {N : Finset (Sym2 V)} {z p : V} (hz : z ≠ w) (hp : p ≠ w)
    (h : s(z, p) ∉ N) : s(z, p) ∉ lpDeleted w N := by
  rw [mem_lpDeleted]
  rintro (h' | ⟨y, hy, hy'⟩)
  · exact h h'
  · rcases eq_swap_or_eq hy' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hz h1
    · exact hp h2

/-- **The cover of the peeled graph, the kept spokes and `Y` meet every triangle of `G`.**  `D` is
the set of `j`-edges of the step (`dEdges`), `O` a set of ends of `N` containing a bound end of each
edge of `D` and at most one end of each edge of `N`, and `Y` consists of the spokes from `j` to the
ends in `O` when `w` and `j` are adjacent, and of `D` otherwise. -/
theorem coverMeets {G : SimpleGraph V} {w j : V} {S : Finset V} {N X' D : Finset (Sym2 V)}
    (hmeets : ∀ t, IsTriangle G t → w ∈ t ∨ ∃ s ∈ S, s ∈ t) (hwS : w ∉ S) (hj : j ∈ S)
    (hsub : N ⊆ layerEdges G w (insert w S))
    (hD : ∀ e ∈ N, e ∈ D ↔ ((∀ x ∈ e, G.Adj j x) ∧ ∀ x ∈ e, s(j, x) ∉ X'))
    (hnoShared : ∀ s ∈ S, s ≠ j → ∀ ⦃x y : V⦄, G.Adj x y → G.Adj w x → G.Adj w y →
        x ∉ insert w S → y ∉ insert w S → ¬ (G.Adj s x ∧ G.Adj s y))
    (hnoHub : ∀ s ∈ S, s ≠ j → ¬ G.Adj w s)
    (hX' : IsTriangleCover (lpPeeled G w N) X')
    {O : Finset V} (hObound : ∀ z ∈ O, ∀ p : V, G.Adj z p → G.Adj w p → p ∉ insert w S → p ∈ ends N)
    (hOj : ∀ z ∈ O, G.Adj j z ∧ s(j, z) ∉ X')
    (hOdisj : ∀ z ∈ O, ∀ z' ∈ O, z ≠ z' → s(z, z') ∉ N)
    (hOD : ∀ e ∈ D, ∃ z ∈ O, z ∈ e)
    {Y : Finset (Sym2 V)} (hYhub : G.Adj w j → ∀ z ∈ O, s(j, z) ∈ Y)
    (hYnohub : ¬ G.Adj w j → D ⊆ Y)
    {t : Finset V} (ht : IsTriangle G t) :
    ∃ e ∈ X' ∪ (ends N \ O).image (fun x => s(w, x)) ∪ Y, EdgeIn e t := by
  classical
  have left : ∀ e ∈ X', e ∈ X' ∪ (ends N \ O).image (fun x => s(w, x)) ∪ Y :=
    fun e he => Finset.mem_union_left _ (Finset.mem_union_left _ he)
  have kept : ∀ z ∈ ends N \ O, s(w, z) ∈ X' ∪ (ends N \ O).image (fun x => s(w, x)) ∪ Y :=
    fun z hz => Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z, hz, rfl⟩))
  have right : ∀ e ∈ Y, e ∈ X' ∪ (ends N \ O).image (fun x => s(w, x)) ∪ Y :=
    fun e he => Finset.mem_union_right _ he
  have hjS : j ∈ insert w S := Finset.mem_insert_of_mem hj
  have hwj : w ≠ j := fun h => hwS (by rw [h]; exact hj)
  have hjw : j ≠ w := fun h => hwj h.symm
  -- a triangle through `w` and an end `z` of `N`: the triangle `{w, j, z}` through the partner, or
  -- the kept spokes, or two dropped ends `z`, `p` joined by an edge of `X'`
  have spokeCase : ∀ t : Finset V, IsTriangle G t → ∀ z p : V, w ∈ t → z ∈ t → p ∈ t →
      z ∈ ends N → z ≠ w → p ≠ w → z ≠ p →
      ∃ e ∈ X' ∪ (ends N \ O).image (fun x => s(w, x)) ∪ Y, EdgeIn e t := by
    intro t ht0 z p hwt hzt hpt hzN hzw hpw hzp
    have hadjwz : G.Adj w z := ht0.2 w hwt z hzt hzw.symm
    have hadjwp : G.Adj w p := ht0.2 w hwt p hpt hpw.symm
    have hadjzp : G.Adj z p := ht0.2 z hzt p hpt hzp
    have hzs : z ∉ insert w S := (adj_of_mem_ends hsub hzN).2
    by_cases hzO : z ∈ O
    · by_cases hpj : p = j
      · -- the hub edge case: the spoke j z lies in Y
        rw [hpj] at hadjwp hpt
        exact ⟨s(j, z), right _ (hYhub hadjwp z hzO), edgeIn_of_mem hpt hzt⟩
      by_cases hpS : p ∈ insert w S
      · exact absurd hadjwp (hnoHub p ((Finset.mem_insert.mp hpS).resolve_left hpw) hpj)
      · have hpN : p ∈ ends N := hObound z hzO p hadjzp hadjwp hpS
        by_cases hpO : p ∈ O
        · -- both ends are dropped: the edge z p is not in N, and {j, z, p} is met by X' through it
          have hzpN : s(z, p) ∉ N := hOdisj z hzO p hpO hzp
          have hps : p ∉ insert w S := (adj_of_mem_ends hsub hpN).2
          have hjz : G.Adj j z := (hOj z hzO).1
          have hjp : G.Adj j p := (hOj p hpO).1
          have hjz' : j ≠ z := fun h => hzs (h ▸ hjS)
          have hjp' : j ≠ p := fun h => hps (h ▸ hjS)
          have hzjN : s(z, j) ∉ N := fun hn =>
            ((mem_layerEdges.mp (hsub hn)).2 j mem_r).2 hjS
          have hpjN : s(p, j) ∉ N := fun hn =>
            ((mem_layerEdges.mp (hsub hn)).2 j mem_r).2 hjS
          have hpzN : s(p, z) ∉ N := fun hn => hzpN (by rw [Sym2.eq_swap] at hn; exact hn)
          have htri' : IsTriangle (lpPeeled G w N) {j, z, p} := by
            refine ⟨Finset.card_eq_three.mpr ⟨j, z, p, hjz', hjp', hzp, rfl⟩, ?_⟩
            intro a ha b hb hab
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with h1 | h1 | h1 <;> rcases hb with h2 | h2 | h2
            · exact absurd (h1.trans h2.symm) hab
            · rw [h1, h2, lpPeeled_adj]
              exact ⟨hjz, not_lpDeleted_of_hub hsub hjS hjw z⟩
            · rw [h1, h2, lpPeeled_adj]
              exact ⟨hjp, not_lpDeleted_of_hub hsub hjS hjw p⟩
            · rw [h1, h2, lpPeeled_adj]
              exact ⟨SimpleGraph.Adj.symm hjz, not_lpDeleted_of_ne hzw hjw hzjN⟩
            · exact absurd (h1.trans h2.symm) hab
            · rw [h1, h2, lpPeeled_adj]
              exact ⟨hadjzp, not_lpDeleted_of_ne hzw hpw hzpN⟩
            · rw [h1, h2, lpPeeled_adj]
              exact ⟨SimpleGraph.Adj.symm hjp, not_lpDeleted_of_ne hpw hjw hpjN⟩
            · rw [h1, h2, lpPeeled_adj]
              exact ⟨SimpleGraph.Adj.symm hadjzp, not_lpDeleted_of_ne hpw hzw hpzN⟩
            · exact absurd (h1.trans h2.symm) hab
          obtain ⟨f, hf, hEf⟩ := hX'.2 {j, z, p} htri'
          have hfab : f ∈ (lpPeeled G w N).edgeFinset := hX'.1 hf
          have hzpX : s(z, p) ∈ X' := by
            induction f using Sym2.inductionOn with
            | _ a b =>
                have hadj' : (lpPeeled G w N).Adj a b :=
                  (SimpleGraph.mem_edgeSet (lpPeeled G w N)).mp
                    ((SimpleGraph.mem_edgeFinset (G := lpPeeled G w N)).mp hfab)
                have hab : a ≠ b := (lpPeeled G w N).ne_of_adj hadj'
                have ha : a ∈ ({j, z, p} : Finset V) := hEf a mem_l
                have hb : b ∈ ({j, z, p} : Finset V) := hEf b mem_r
                simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
                rcases ha with h1 | h1 | h1 <;> rcases hb with h2 | h2 | h2
                · exact absurd (h1.trans h2.symm) hab
                · rw [h1, h2] at hf
                  exact absurd hf ((hOj z hzO).2)
                · rw [h1, h2] at hf
                  exact absurd hf ((hOj p hpO).2)
                · rw [h1, h2, Sym2.eq_swap] at hf
                  exact absurd hf ((hOj z hzO).2)
                · exact absurd (h1.trans h2.symm) hab
                · rw [h1, h2] at hf
                  exact hf
                · rw [h1, h2, Sym2.eq_swap] at hf
                  exact absurd hf ((hOj p hpO).2)
                · rw [h1, h2, Sym2.eq_swap] at hf
                  exact hf
                · exact absurd (h1.trans h2.symm) hab
          exact ⟨s(z, p), left _ hzpX, edgeIn_of_mem hzt hpt⟩
        · exact ⟨s(w, p), kept p (Finset.mem_sdiff.mpr ⟨hpN, hpO⟩), edgeIn_of_mem hwt hpt⟩
    · exact ⟨s(w, z), kept z (Finset.mem_sdiff.mpr ⟨hzN, hzO⟩), edgeIn_of_mem hwt hzt⟩
  rcases Classical.em (∀ x ∈ t, ∀ y ∈ t, x ≠ y → (lpPeeled G w N).Adj x y) with htri | htri
  · obtain ⟨e, he, hE⟩ := hX'.2 t ⟨ht.1, htri⟩
    exact ⟨e, left e he, hE⟩
  · obtain ⟨x, hx, y, hy, hxy, hadj⟩ :
      ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬ (lpPeeled G w N).Adj x y := by
      apply Classical.byContradiction
      intro hcon
      apply htri
      intro x hx y hy hxy
      apply Classical.byContradiction
      intro h
      exact hcon ⟨x, hx, y, hy, hxy, h⟩
    obtain ⟨p, hpx, hpy, rfl, hadjpx, hadjpy⟩ := exists_third_of_mem_triangle ht hx hy hxy
    have hxm : x ∈ ({x, y, p} : Finset V) := by simp
    have hym : y ∈ ({x, y, p} : Finset V) := by simp
    have hpm : p ∈ ({x, y, p} : Finset V) := by simp
    have hdel : s(x, y) ∈ lpDeleted w N := by
      rcases Classical.em (s(x, y) ∈ lpDeleted w N) with h | h
      · exact h
      · exact absurd (lpPeeled_adj.mpr ⟨ht.2 x hxm y hym hxy, h⟩) hadj
    have hadjxy : G.Adj x y := ht.2 x hxm y hym hxy
    have hadjxp : G.Adj x p := ht.2 x hxm p hpm hpx.symm
    have hadjyp : G.Adj y p := ht.2 y hym p hpm hpy.symm
    rcases mem_lpDeleted.mp hdel with heN | ⟨z, hz, hz'⟩
    · -- the edge x y lies in N
      have hxN : x ∈ ends N := mem_of_mem_edge heN mem_l
      have hyN : y ∈ ends N := mem_of_mem_edge heN mem_r
      have hxs : x ∉ insert w S := (adj_of_mem_ends hsub hxN).2
      have hys : y ∉ insert w S := (adj_of_mem_ends hsub hyN).2
      have hxw : x ≠ w := fun h => hxs (by simp [h])
      have hyw : y ≠ w := fun h => hys (by simp [h])
      by_cases hpw : p = w
      · -- the triangle {x, y, w}
        exact spokeCase {x, y, p} ht x y (by simp [hpw]) hxm hym hxN hxw hyw hxy
      by_cases hxw' : x = w
      · -- the triangle {w, y, p}
        exact spokeCase {x, y, p} ht y p (by simp [hxw']) hym hpm hyN hyw hpw hpy.symm
      by_cases hyw' : y = w
      · -- the triangle {x, w, p}
        exact spokeCase {x, y, p} ht x p (by simp [hyw']) hxm hpm hxN hxw hpw hpx.symm
      -- x, y, p are all different from w
      by_cases hpS : p ∈ insert w S
      · have hpS' : p ∈ S := (Finset.mem_insert.mp hpS).resolve_left hpw
        by_cases hpj : p = j
        · -- the triangle {j, x, y}: met by a spoke from j lying in X', or by Y
          rw [hpj] at hadjxp hadjyp
          by_cases hxj : s(j, x) ∈ X'
          · exact ⟨s(j, x), left _ hxj, edgeIn_of_mem (by simp [hpj]) hxm⟩
          by_cases hyj : s(j, y) ∈ X'
          · exact ⟨s(j, y), left _ hyj, edgeIn_of_mem (by simp [hpj]) hym⟩
          have hDxy : s(x, y) ∈ D := (hD s(x, y) heN).mpr
            ⟨fun q hq => by
              rcases Sym2.mem_iff.mp hq with rfl | rfl
              · exact SimpleGraph.Adj.symm hadjxp
              · exact SimpleGraph.Adj.symm hadjyp,
            fun q hq => by
              rcases Sym2.mem_iff.mp hq with rfl | rfl
              · exact hxj
              · exact hyj⟩
          by_cases hwja : G.Adj w j
          · obtain ⟨q, hqO, hqE⟩ := hOD _ hDxy
            rcases Sym2.mem_iff.mp hqE with hq1 | hq2
            · rw [hq1] at hqO
              exact ⟨s(j, x), right _ (hYhub hwja x hqO), edgeIn_of_mem (by simp [hpj]) hxm⟩
            · rw [hq2] at hqO
              exact ⟨s(j, y), right _ (hYhub hwja y hqO), edgeIn_of_mem (by simp [hpj]) hym⟩
          · exact ⟨s(x, y), right _ (hYnohub hwja hDxy), edgeIn_of_mem hxm hym⟩
        · exact absurd ⟨SimpleGraph.Adj.symm hadjxp, SimpleGraph.Adj.symm hadjyp⟩
            (hnoShared p hpS' hpj hadjxy (adj_of_mem_ends hsub hxN).1 (adj_of_mem_ends hsub hyN).1 hxs hys)
      · -- p is outside the hub set: the triangle avoids every hub
        rcases hmeets {x, y, p} ht with h | ⟨s, hs, hst⟩
        · have hw' : w ∉ ({x, y, p} : Finset V) := by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (hc | hc | hc)
            · exact hxw' hc.symm
            · exact hyw' hc.symm
            · exact hpw hc.symm
          exact absurd h hw'
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hst
          have hins : s ∈ insert w S := Finset.mem_insert_of_mem hs
          rcases hst with hc | hc | hc
          · exact (hxs (by rw [← hc]; exact hins)).elim
          · exact (hys (by rw [← hc]; exact hins)).elim
          · exact (hpS (by rw [← hc]; exact hins)).elim
    · -- the edge x y is a spoke w z
      rcases eq_swap_or_eq hz' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · -- x = w, y = z
        have hzN : y ∈ ends N := by rw [h2]; exact hz
        exact spokeCase {x, y, p} ht y p (by rw [← h1]; exact hxm) hy hpm hzN
          (fun h => hxy (h1.trans h.symm)) (fun h => hpx (h.trans h1.symm)) (fun h => hpy h.symm)
      · -- y = w, x = z
        have hzN : x ∈ ends N := by rw [h1]; exact hz
        exact spokeCase {x, y, p} ht x p (by rw [← h2]; exact hy) hx hpm hzN
          (fun h => hxy (h.trans h2.symm)) (fun h => hpy (h.trans h2.symm)) (fun h => hpx h.symm)

/-- **The cover produced by an elimination order, bounded by twice any packing bound.** -/
theorem hubPeel_cover_le {G : SimpleGraph V} {S : Finset V} (h : HubPeel G S) :
    ∀ {k : ℕ}, (∀ T, G.IsTrianglePacking T → T.card ≤ k) →
    ∃ X : Finset (Sym2 V), IsTriangleCover G X ∧ X.card ≤ 2 * k := by
  induction h with
  | base G hab meets =>
      intro k hk
      exact two_hub_cover_le hab meets hk
  | step G w j S hw hj hmeet hShared hHub N hN hsub hmax rest ih =>
      intro k hk
      have hpack : ∀ T : Finset (Finset V), (lpPeeled G w N).IsTrianglePacking T →
          T.card + N.card ≤ k := by
        intro T hT
        obtain ⟨hP, hcard⟩ := lpPeeled_isTrianglePacking hN hsub hT
        have := hk _ hP
        rw [hcard] at this
        exact this
      have hk' : ∀ T : Finset (Finset V), (lpPeeled G w N).IsTrianglePacking T → T.card ≤ k - N.card := by
        intro T hT
        have := hpack T hT
        omega
      obtain ⟨X', hX', hcard⟩ := ih (k := k - N.card) hk'
      have hNk : N.card ≤ k := by
        have := hpack ∅
          ⟨fun t ht => absurd ht (Finset.notMem_empty t), fun s hs _ _ _ => absurd hs (Finset.notMem_empty s)⟩
        simpa using this
      -- the j-edges of the step
      obtain ⟨D, hDmem⟩ : ∃ D : Finset (Sym2 V), ∀ e, e ∈ D ↔
          (e ∈ N ∧ (∀ x ∈ e, G.Adj j x) ∧ ∀ x ∈ e, s(j, x) ∉ X') :=
        ⟨dEdges G j N X', fun e => mem_dEdges⟩
      have hex : ∀ e ∈ D, ∃ x ∈ e, Bound G w S N x := fun e he =>
        exists_bound_end hmeet hN hsub hmax ((hDmem e).mp he).1
      have hpick : ∀ e ∈ D, pickBound G w S N e ∈ e ∧ Bound G w S N (pickBound G w S N e) :=
        fun e he => pickBound_spec (hex e he)
      -- one bound end of each edge of D
      obtain ⟨O, hOmem⟩ : ∃ O : Finset V, ∀ z, z ∈ O ↔ ∃ e ∈ D, pickBound G w S N e = z :=
        ⟨D.image (pickBound G w S N), fun z => Finset.mem_image⟩
      have hOD : ∀ e ∈ D, ∃ z ∈ O, z ∈ e := fun e he =>
        ⟨pickBound G w S N e, (hOmem _).mpr ⟨e, he, rfl⟩, (hpick e he).1⟩
      have hOsub : O ⊆ ends N := by
        intro z hz
        obtain ⟨e, he, rfl⟩ := (hOmem z).mp hz
        exact mem_of_mem_edge ((hDmem e).mp he).1 (hpick e he).1
      have hOj : ∀ z ∈ O, G.Adj j z ∧ s(j, z) ∉ X' := by
        intro z hz
        obtain ⟨e, he, rfl⟩ := (hOmem z).mp hz
        exact ⟨(hDmem e).mp he |>.2.1 _ (hpick e he).1, (hDmem e).mp he |>.2.2 _ (hpick e he).1⟩
      have hOdisj : ∀ z ∈ O, ∀ z' ∈ O, z ≠ z' → s(z, z') ∉ N := by
        intro z hz z' hz' hzz' hn
        obtain ⟨e, he, rfl⟩ := (hOmem z).mp hz
        obtain ⟨e', he', rfl⟩ := (hOmem z').mp hz'
        have heN : e ∈ N := ((hDmem e).mp he).1
        have heN' : e' ∈ N := ((hDmem e').mp he').1
        have heq : e = e' :=
          ((eq_of_mem_ends hN heN hn (hpick e he).1 mem_l)).trans
            ((eq_of_mem_ends hN heN' hn (hpick e' he').1 mem_r)).symm
        rw [heq] at hzz'
        exact absurd rfl hzz'
      have hObound : ∀ z ∈ O, ∀ p : V, G.Adj z p → G.Adj w p → p ∉ insert w S → p ∈ ends N := by
        intro z hz p h1 h2 h3
        obtain ⟨e, he, rfl⟩ := (hOmem z).mp hz
        exact (hpick e he).2 p h1 h2 h3
      have hends : (ends N).card = 2 * N.card := card_ends hN (hsub.trans (layerEdges_subset (G := G)))
      have hODc : D.card = O.card := by
        have hOeq : O = D.image (pickBound G w S N) := by
          ext z
          rw [hOmem z]
          exact Finset.mem_image.symm
        have hinj : Set.InjOn (pickBound G w S N) D := by
          intro e he e' he' hEq
          exact eq_of_mem_ends hN ((hDmem e).mp he).1 ((hDmem e').mp he').1
            (by rw [← hEq]; exact (hpick e he).1) (hpick e' he').1
        rw [hOeq, Finset.card_image_of_injOn hinj]
      -- Y: the spokes from j to the dropped ends when w and j are adjacent, and D otherwise
      obtain ⟨Y, hYhub, hYnohub, hYcard, hYsub⟩ : ∃ Y : Finset (Sym2 V),
          (G.Adj w j → ∀ z ∈ O, s(j, z) ∈ Y) ∧ (¬ G.Adj w j → D ⊆ Y) ∧ Y.card ≤ O.card ∧
            ∀ e ∈ Y, e ∈ G.edgeFinset := by
        by_cases hwja : G.Adj w j
        · refine ⟨O.image (fun x => s(j, x)), fun _ z hz => Finset.mem_image.mpr ⟨z, hz, rfl⟩,
            fun h => absurd hwja h, Finset.card_image_le, ?_⟩
          intro e he
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
          exact adj_edge_mem (G := G) (hOj x hx).1
        · refine ⟨D, fun h => absurd h hwja, fun _ e he => he, ?_, fun e he => ?_⟩
          · rw [← hODc]
          · exact layerEdges_subset (G := G) (hsub ((hDmem e).mp he).1)
      refine ⟨X' ∪ (ends N \ O).image (fun x => s(w, x)) ∪ Y, ⟨?_, ?_⟩, ?_⟩
      · refine Finset.union_subset ?_ hYsub
        refine Finset.union_subset ?_ ?_
        · intro e he
          induction e using Sym2.inductionOn with
          | _ a b =>
              exact SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet G).mpr
                ((lpPeeled_adj.mp ((SimpleGraph.mem_edgeSet (lpPeeled G w N)).mp
                  (SimpleGraph.mem_edgeFinset.mp (hX'.1 he)))).1))
        · refine Finset.image_subset_iff.mpr (fun x hx => ?_)
          exact adj_edge_mem (adj_of_mem_ends hsub (Finset.mem_sdiff.mp hx).1).1
      · intro t ht
        exact coverMeets hmeet hw hj hsub
          (fun e he => ⟨fun h => ((hDmem e).mp h).2, fun h => (hDmem e).mpr ⟨he, h⟩⟩) hShared hHub hX'
          hObound hOj hOdisj hOD hYhub hYnohub ht
      · have h5a : ((ends N \ O).image (fun x => s(w, x))).card + Y.card ≤ (ends N \ O).card + O.card :=
          add_le_add (Finset.card_image_le : _ ≤ (ends N \ O).card) hYcard
        have h4 : (ends N \ O).card = 2 * N.card - O.card := by
          rw [Finset.card_sdiff_of_subset hOsub, hends]
        have hO2 : O.card ≤ (ends N).card := Finset.card_le_card hOsub
        rw [hends] at hO2
        rw [h4] at h5a
        have h5b : ((ends N \ O).image (fun x => s(w, x))).card + Y.card ≤ 2 * N.card := by omega
        have h6 : X'.card + ((ends N \ O).image (fun x => s(w, x))).card + Y.card ≤
            2 * (k - N.card) + 2 * N.card := by
          have := add_le_add hcard h5b
          omega
        have h7 : 2 * (k - N.card) + 2 * N.card ≤ 2 * k := by omega
        exact le_trans (Finset.card_union_le _ _) (le_trans
          (add_le_add (Finset.card_union_le X' ((ends N \ O).image (fun x => s(w, x)))) (le_refl _))
          (le_trans h6 h7))

/-- **Tuza's inequality along an elimination order.** -/
theorem hubPeel_thm {G : SimpleGraph V} {S : Finset V} (h : HubPeel G S) : tau G ≤ 2 * nu G := by
  obtain ⟨X, hX, hcard⟩ := hubPeel_cover_le h (fun T hT => le_nu hT)
  exact le_trans (tau_le hX) (by omega)

/-- **The upstream shape.**  The statement of `Erdos167.erdos_167` holds for every graph with an
elimination order of one of its hub sets. -/
theorem hubPeel_erdos_167_thm {G : SimpleGraph V} {S : Finset V} (h : HubPeel G S) (k : ℕ)
    (hk : ∀ T, G.IsTrianglePacking T → T.card ≤ k) : G.CanBeMadeTriangleFree (2 * k) := by
  obtain ⟨X, hX, hcard⟩ := hubPeel_cover_le h hk
  exact canBeMadeTriangleFree_of_cover hX hcard

/-! ## Three hubs: the Leaf-Peel Theorem -/

/-- Three hubs `w`, `j`, `r`: every triangle of `G` contains one of them; the three are distinct;
`w` is not adjacent to `r`; and no edge of `G` outside `{j, r}` has both ends adjacent to both `w`
and `r`. -/
structure LeafPeel (G : SimpleGraph V) (w j r : V) : Prop where
  w_ne_j : w ≠ j
  w_ne_r : w ≠ r
  j_ne_r : j ≠ r
  meets : ∀ t, IsTriangle G t → w ∈ t ∨ j ∈ t ∨ r ∈ t
  not_adj_wr : ¬ G.Adj w r
  no_shared : ∀ ⦃x y : V⦄, G.Adj x y → G.Adj w x → G.Adj w y → x ≠ j → y ≠ j → x ≠ r → y ≠ r →
    ¬ (G.Adj r x ∧ G.Adj r y)

/-- A leaf-peel triple gives an elimination order of its hub set: `w` is peeled with partner `j`,
and `j`, `r` are left. -/
theorem hubPeel_of_leafPeel {G : SimpleGraph V} {w j r : V} (h : LeafPeel G w j r) :
    HubPeel G {w, j, r} := by
  obtain ⟨N, hN, hsub, hmax⟩ := lam_spec G w {w, j, r}
  have hw : w ∉ ({j, r} : Finset V) := by simp [h.w_ne_j, h.w_ne_r]
  have hjr : j ∈ ({j, r} : Finset V) := by simp
  refine HubPeel.step G w j {j, r} hw hjr (fun t ht => ?_) ?_ ?_ N hN hsub hmax ?_
  · rcases h.meets t ht with hw' | hj | hr
    · exact Or.inl hw'
    · exact Or.inr ⟨j, hjr, hj⟩
    · exact Or.inr ⟨r, by simp, hr⟩
  · intro s hs hsj x y hxy hwx hwy hxS hyS
    have hrs : r = s := by
      rcases Finset.mem_insert.mp hs with hc | hc
      · exact absurd hc hsj
      · exact (Finset.mem_singleton.mp hc).symm
    subst hrs
    have hxj : x ≠ j := fun hc => hxS (by simp [hc])
    have hyj : y ≠ j := fun hc => hyS (by simp [hc])
    have hxr : x ≠ r := fun hc => hxS (by simp [hc])
    have hyr : y ≠ r := fun hc => hyS (by simp [hc])
    exact h.no_shared hxy hwx hwy hxj hyj hxr hyr
  · intro s hs hsj hsadj
    have hrs : r = s := by
      rcases Finset.mem_insert.mp hs with hc | hc
      · exact absurd hc hsj
      · exact (Finset.mem_singleton.mp hc).symm
    subst hrs
    exact h.not_adj_wr hsadj
  · refine HubPeel.base _ h.j_ne_r (fun t ht => ?_)
    have hm : ∀ t, IsTriangle G t → w ∈ t ∨ ∃ s ∈ ({j, r} : Finset V), s ∈ t := by
      intro t ht
      rcases h.meets t ht with hw' | hj | hr
      · exact Or.inl hw'
      · exact Or.inr ⟨j, hjr, hj⟩
      · exact Or.inr ⟨r, by simp, hr⟩
    rcases lpPeeled_meets hN hsub hmax hm ht with ⟨s, hs, hst⟩
    rcases Finset.mem_insert.mp hs with hc | hc
    · exact Or.inl (by rw [← hc]; exact hst)
    · exact Or.inr (by rw [← Finset.mem_singleton.mp hc]; exact hst)

/-- **Leaf-Peel Theorem.**  If `w`, `j`, `r` meet every triangle of `G`, `w` is not adjacent to `r`,
and no edge of `G` outside `{j, r}` has both ends adjacent to both `w` and `r`, then `tau G ≤ 2 * nu G`. -/
theorem leaf_peel_thm {G : SimpleGraph V} {w j r : V} (h : LeafPeel G w j r) : tau G ≤ 2 * nu G :=
  hubPeel_thm (hubPeel_of_leafPeel h)

/-- **The upstream shape.**  The statement of `Erdos167.erdos_167` holds for every graph with three
vertices as in `leaf_peel_thm`. -/
theorem leaf_peel_erdos_167_thm {G : SimpleGraph V} {w j r : V} (h : LeafPeel G w j r) (k : ℕ)
    (hk : ∀ T, G.IsTrianglePacking T → T.card ≤ k) : G.CanBeMadeTriangleFree (2 * k) :=
  hubPeel_erdos_167_thm (hubPeel_of_leafPeel h) k hk


/-! ## Any number of hubs: the hub graph -/

/-- The edge set of a graph on a finite vertex type is finite. -/
theorem finite_edgeSet_of_fintype {V : Type*} [Fintype V] (G : SimpleGraph V) : Finite G.edgeSet :=
  @Finite.of_fintype _ (Set.Finite.fintype (Set.Finite.ofFinset G.edgeFinset (fun _ => G.mem_edgeFinset)))

/-- The hub graph of the hubs `S` of `G`, with the hub set `T` as reference: two hubs are adjacent
when `G` has the edge between them, or when an edge of `G` outside `T` has both ends adjacent to
both. -/
def hubGraphOn (G : SimpleGraph V) (S T : Finset V) : SimpleGraph V where
  Adj a b := a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (G.Adj a b ∨
    ∃ x y : V, x ∉ T ∧ y ∉ T ∧ G.Adj x y ∧ G.Adj a x ∧ G.Adj a y ∧ G.Adj b x ∧ G.Adj b y)
  symm := ⟨fun a b h => by
    obtain ⟨ha, hb, hne, h⟩ := h
    refine ⟨hb, ha, hne.symm, ?_⟩
    rcases h with h | ⟨x, y, hx, hy, hxy, hax, hay, hbx, hby⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨x, y, hx, hy, hxy, hbx, hby, hax, hay⟩⟩
  loopless := ⟨fun a h => h.2.2.1 rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem hubGraphOn_adj {G : SimpleGraph V} {S T : Finset V} {a b : V} (ha : a ∈ S) (hb : b ∈ S)
    (hne : a ≠ b) (h : G.Adj a b ∨ ∃ x y : V, x ∉ T ∧ y ∉ T ∧ G.Adj x y ∧ G.Adj a x ∧ G.Adj a y ∧
      G.Adj b x ∧ G.Adj b y) : (hubGraphOn G S T).Adj a b := ⟨ha, hb, hne, h⟩

omit [Fintype V] [DecidableEq V] in
theorem hubGraphOn_adj_mem' {G : SimpleGraph V} {S T : Finset V} {a b : V}
    (h : (hubGraphOn G S T).Adj a b) : a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (G.Adj a b ∨
      ∃ x y : V, x ∉ T ∧ y ∉ T ∧ G.Adj x y ∧ G.Adj a x ∧ G.Adj a y ∧ G.Adj b x ∧ G.Adj b y) := h

/-- The hub graph of the hub set `S`: the reference is `S` itself.  Two hubs are adjacent when `G`
has the edge between them, or when an edge of `G` outside `S` has both ends adjacent to both. -/
def hubGraph (G : SimpleGraph V) (S : Finset V) : SimpleGraph V := hubGraphOn G S S

omit [Fintype V] [DecidableEq V] in
theorem hubGraphOn_mono {G G' : SimpleGraph V} (hG : G ≤ G') {S₁ S₂ T₁ T₂ : Finset V}
    (hS : S₁ ⊆ S₂) (hT : T₂ ⊆ T₁) : hubGraphOn G S₁ T₁ ≤ hubGraphOn G' S₂ T₂ := by
  intro a b hab
  obtain ⟨ha, hb, hne, h⟩ := hubGraphOn_adj_mem' hab
  refine hubGraphOn_adj (hS ha) (hS hb) hne ?_
  rcases h with h | ⟨x, y, hx, hy, hxy, hax, hay, hbx, hby⟩
  · exact Or.inl (hG h)
  · refine Or.inr ⟨x, y, fun hc => hx (hT hc), fun hc => hy (hT hc), hG hxy, hG hax, hG hay, hG hbx,
      hG hby⟩

omit [Fintype V] [DecidableEq V] in
/-- The hub graph has no edge with an end outside the hub set. -/
theorem hubGraphOn_adj_mem {G : SimpleGraph V} {S T : Finset V} {a b : V}
    (h : (hubGraphOn G S T).Adj a b) : a ∈ S ∧ b ∈ S :=
  ⟨(hubGraphOn_adj_mem' h).1, (hubGraphOn_adj_mem' h).2.1⟩


end Book167

namespace SimpleGraph

/-- **A graph without cycles has a vertex of the nonempty vertex set `S`, among whose vertices all
its edges lie, that is adjacent to at most one vertex.**  Otherwise every vertex of `S` has two
different neighbours; the end `v` of a longest path `p` is such a vertex, and a neighbour of `v`
other than the penultimate vertex of `p` lies on `p` (or `p` could be extended), so it would have
to be the penultimate vertex. -/
theorem IsAcyclic.exists_adj_subsingleton {V : Type*} [Fintype V] {G : SimpleGraph V} (h : G.IsAcyclic)
    {S : Finset V} (hS : S.Nonempty) (hsub : ∀ ⦃a b : V⦄, G.Adj a b → a ∈ S ∧ b ∈ S)
    (hfin : Finite G.edgeSet) :
    ∃ v ∈ S, ∀ a b : V, G.Adj v a → G.Adj v b → a = b ∨ a = v ∨ b = v := by
  classical
  have vne : Nonempty V := by
    obtain ⟨v₀, -⟩ := hS
    exact ⟨v₀⟩
  by_contra hcon
  have hex : ∀ v ∈ S, ∃ a b : V, G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧ a ≠ v ∧ b ≠ v := by
    intro v hv
    by_contra hc
    apply hcon
    refine ⟨v, hv, ?_⟩
    intro a b hadj1 hadj2
    by_cases h1 : a = b
    · exact Or.inl h1
    by_cases h2 : a = v
    · exact Or.inr (Or.inl h2)
    by_cases h3 : b = v
    · exact Or.inr (Or.inr h3)
    · exact absurd ⟨a, b, hadj1, hadj2, h1, h2, h3⟩ hc
  obtain ⟨v₀, hv₀⟩ := hS
  obtain ⟨a₀, -, hadj₀, -, -, -, -⟩ := hex v₀ hv₀
  obtain ⟨u, v, p, hp, hmax⟩ :=
    @SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length V G vne hfin
  have hle : 1 ≤ p.length := by
    have h1 := hmax v₀ a₀ hadj₀.toWalk (SimpleGraph.Walk.IsPath.of_adj hadj₀)
    rw [SimpleGraph.Adj.length_toWalk] at h1
    exact h1
  have hnil : ¬ p.Nil := by
    intro hn
    have h0 := SimpleGraph.Walk.length_eq_zero_iff.mpr hn
    rw [h0] at hle
    exact absurd hle (by omega)
  have hpen := p.adj_penultimate hnil
  obtain ⟨-, hvS⟩ := hsub hpen
  obtain ⟨a, b, hadj1, hadj2, hab, hav, hbv⟩ := hex v hvS
  obtain ⟨w, hadjw, hwpen, hwv⟩ : ∃ w : V, G.Adj v w ∧ w ≠ p.penultimate ∧ w ≠ v := by
    by_cases h1 : a = p.penultimate
    · exact ⟨b, hadj2, fun h => hab (h1.trans h.symm), hbv⟩
    · exact ⟨a, hadj1, h1, hav⟩
  have hsupp : w ∈ p.support := by
    by_contra hns
    have hlen := hmax u w (p.concat hadjw) (hp.concat hns hadjw)
    rw [SimpleGraph.Walk.length_concat] at hlen
    omega
  exact hwpen (h.eq_penultimate_of_adj_end hp hadjw hsupp)

end SimpleGraph

@[expose] public section

namespace Book167

open Classical SimpleGraph Relation Sum

universe u v

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **A hub set whose hub graph has no cycle admits an elimination order.**  Along the induction the
hubs peeled so far are each adjacent in `G` to at most one of the hubs left (`hinv`). -/
theorem hubPeel_of_isAcyclic {G : SimpleGraph V} {S : Finset V} (hS : 2 ≤ S.card)
    (hmeets : ∀ t, IsTriangle G t → ∃ s ∈ S, s ∈ t) (hacy : (hubGraph G S).IsAcyclic) :
    HubPeel G S := by
  classical
  have key : ∀ n : ℕ, ∀ (G : SimpleGraph V) (S' : Finset V), S'.card = n → 2 ≤ n → S' ⊆ S →
      (∀ t, IsTriangle G t → ∃ s ∈ S', s ∈ t) → (hubGraphOn G S' S).IsAcyclic →
      (∀ x ∈ S, x ∉ S' → ∀ a ∈ S', ∀ b ∈ S', G.Adj x a → G.Adj x b → a = b) → HubPeel G S' := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro G S' hcard h2 hsub hmeet hacy hinv
        by_cases h2' : S'.card = 2
        · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2'
          refine HubPeel.base G hab (fun t ht => ?_)
          obtain ⟨s, hs, hst⟩ := hmeet t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl
          · exact Or.inl hst
          · exact Or.inr hst
        · have h3 : 3 ≤ S'.card := by omega
          obtain ⟨w, hw, hleaf⟩ :=
            SimpleGraph.IsAcyclic.exists_adj_subsingleton hacy (S := S') (Finset.card_pos.mp (by omega))
              (fun a b h => hubGraphOn_adj_mem h) (finite_edgeSet_of_fintype _)
          -- the partner of `w`
          obtain ⟨j, hj, hjw, hpartner⟩ : ∃ j ∈ S'.erase w, j ≠ w ∧
              ∀ s ∈ S', (hubGraphOn G S' S).Adj w s → s = j := by
            by_cases hex : ∃ s : V, s ∈ S' ∧ (hubGraphOn G S' S).Adj w s
            · obtain ⟨s, hs, hadj⟩ := hex
              have hsw : s ≠ w := ((hubGraphOn G S' S).ne_of_adj hadj).symm
              refine ⟨s, Finset.mem_erase.mpr ⟨hsw, hs⟩, hsw, fun t ht hadjt => ?_⟩
              have htw : t ≠ w := ((hubGraphOn G S' S).ne_of_adj hadjt).symm
              rcases hleaf s t hadj hadjt with hc | hc | hc
              · exact hc.symm
              · exact absurd hc hsw
              · exact absurd hc htw
            · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S'.card)
              have : ∃ j ∈ S', j ≠ w := by
                by_cases hc : a = w
                · exact ⟨b, hb, fun h => hab (hc.trans h.symm)⟩
                · exact ⟨a, ha, hc⟩
              obtain ⟨j, hj, hjw⟩ := this
              exact ⟨j, Finset.mem_erase.mpr ⟨hjw, hj⟩, hjw,
                (fun t ht hadjt => absurd ⟨t, ht, hadjt⟩ hex)⟩
          have hwE : w ∉ S'.erase w := Finset.notMem_erase w S'
          have hjE : j ∈ S'.erase w := hj
          have hsubS' : S'.erase w ⊆ S' := Finset.erase_subset _ _
          obtain ⟨N, hN, hsubN, hmax⟩ := lam_spec G w (insert w (S'.erase w))
          rw [← Finset.insert_erase hw]
          refine HubPeel.step G w j (S'.erase w) hwE hjE (fun t ht => ?_) ?_ ?_ N hN hsubN hmax ?_
          · obtain ⟨s, hs, hst⟩ := hmeet t ht
            by_cases hw' : s = w
            · exact Or.inl (by rw [← hw']; exact hst)
            · exact Or.inr ⟨s, Finset.mem_erase.mpr ⟨hw', hs⟩, hst⟩
          · intro s hs hsj x y hxy hwx hwy hxS hyS
            rintro ⟨hsx, hsy⟩
            have hsS' : s ∈ S' := (Finset.mem_erase.mp hs).2
            have hsw : s ≠ w := fun h => (Finset.mem_erase.mp hs).1 h
            by_cases hxT : x ∈ S
            · have hx' : x ∉ S' := fun hc => hxS (by rw [Finset.insert_erase hw]; exact hc)
              exact hsw ((hinv x hxT hx' w hw s hsS' (SimpleGraph.Adj.symm hwx)
                (SimpleGraph.Adj.symm hsx)).symm)
            · by_cases hyT : y ∈ S
              · have hy' : y ∉ S' := fun hc => hyS (by rw [Finset.insert_erase hw]; exact hc)
                exact hsw ((hinv y hyT hy' w hw s hsS' (SimpleGraph.Adj.symm hwy)
                  (SimpleGraph.Adj.symm hsy)).symm)
              · exact hsj (hpartner s hsS'
                  (hubGraphOn_adj hw hsS' hsw.symm
                    (Or.inr ⟨x, y, hxT, hyT, hxy, hwx, hwy, hsx, hsy⟩)))
          · intro s hs hsj hsadj
            have hsS' : s ∈ S' := (Finset.mem_erase.mp hs).2
            have hsw : s ≠ w := fun h => (Finset.mem_erase.mp hs).1 h
            exact hsj (hpartner s hsS' (hubGraphOn_adj hw hsS' hsw.symm (Or.inl hsadj)))
          · -- the residual graph and hub set
            have hcard' : (S'.erase w).card = n - 1 := by
              rw [Finset.card_erase_of_mem hw, hcard]
            have hpeeled : w ∉ S'.erase w := Finset.notMem_erase w S'
            refine ih (n - 1) (by omega) (lpPeeled G w N) (S'.erase w) hcard' (by omega)
              (hsubS'.trans hsub) ?_ ?_ ?_
            · have hm : ∀ t, IsTriangle G t → w ∈ t ∨ ∃ s ∈ S'.erase w, s ∈ t := by
                intro t ht
                obtain ⟨s, hs, hst⟩ := hmeet t ht
                by_cases hw' : s = w
                · exact Or.inl (by rw [← hw']; exact hst)
                · exact Or.inr ⟨s, Finset.mem_erase.mpr ⟨hw', hs⟩, hst⟩
              intro t ht
              exact lpPeeled_meets hN hsubN hmax hm ht
            · exact SimpleGraph.IsAcyclic.anti
                (hubGraphOn_mono (lpPeeled_le G w N) hsubS' (le_refl _)) hacy
            · intro x hx hx' a ha b hb h1 h2
              have hane : w ≠ a := fun h => (Finset.mem_erase.mp ha).1 h.symm
              have hbne : w ≠ b := fun h => (Finset.mem_erase.mp hb).1 h.symm
              by_cases hxw : x = w
              · rw [hxw] at h1 h2
                exact ((hpartner a (hsubS' ha)
                    (hubGraphOn_adj hw (hsubS' ha) hane (Or.inl (lpPeeled_adj.mp h1).1))).trans
                  (hpartner b (hsubS' hb)
                    (hubGraphOn_adj hw (hsubS' hb) hbne (Or.inl (lpPeeled_adj.mp h2).1))).symm)
              · exact hinv x hx (fun hc => hx' (Finset.mem_erase.mpr ⟨hxw, hc⟩)) a (hsubS' ha) b (hsubS' hb)
                  (lpPeeled_adj.mp h1).1 (lpPeeled_adj.mp h2).1
  refine key S.card G S rfl hS (subset_refl _) hmeets hacy (fun x hx hx' _ _ _ _ _ => ?_)
  exact absurd hx hx'

/-! ## Any number of hubs: the theorems -/

/-- **Forest Theorem.**  If at least two hubs meet every triangle of `G` and their hub graph has no
cycle, then `tau G ≤ 2 * nu G`. -/
theorem forest_hub_thm {G : SimpleGraph V} {S : Finset V} (hS : 2 ≤ S.card)
    (hmeets : ∀ t, IsTriangle G t → ∃ s ∈ S, s ∈ t) (hacy : (hubGraph G S).IsAcyclic) :
    tau G ≤ 2 * nu G :=
  hubPeel_thm (hubPeel_of_isAcyclic hS hmeets hacy)

/-- **The upstream shape.**  The statement of `Erdos167.erdos_167` holds for every graph with a hub
set whose hub graph has no cycle. -/
theorem forest_hub_erdos_167_thm {G : SimpleGraph V} {S : Finset V} (hS : 2 ≤ S.card)
    (hmeets : ∀ t, IsTriangle G t → ∃ s ∈ S, s ∈ t) (hacy : (hubGraph G S).IsAcyclic) (k : ℕ)
    (hk : ∀ T, G.IsTrianglePacking T → T.card ≤ k) : G.CanBeMadeTriangleFree (2 * k) :=
  hubPeel_erdos_167_thm (hubPeel_of_isAcyclic hS hmeets hacy) k hk

omit [Fintype V] [DecidableEq V] in
/-- **Every graph with a hub set whose hub graph has no cycle is `K₅`-free.**  A 5-clique has at least
three hubs (otherwise three of its vertices lie outside the hub set and form a triangle meeting no
hub), and these are pairwise adjacent in the hub graph; but a graph without cycles has a vertex of
`{a, b, c}` with at most one neighbour there. -/
theorem K5_free_of_forest_hubs_thm {G : SimpleGraph V} {S : Finset V}
    (hmeets : ∀ t, IsTriangle G t → ∃ s ∈ S, s ∈ t) (hacy : (hubGraph G S).IsAcyclic) :
    G.CliqueFree 5 := by
  classical
  rintro K hK
  have hadj : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b := hK.isClique
  -- at least three vertices of the clique are hubs
  have hKS : 3 ≤ (K ∩ S).card := by
    by_contra hc
    have hcard : (K \ S).card = K.card - (K ∩ S).card := by
      rw [Finset.card_sdiff, Finset.inter_comm]
    rw [hK.card_eq] at hcard
    obtain ⟨L, hLsub, hLcard⟩ :=
      Finset.exists_subset_card_eq (s := K \ S) (by omega : 3 ≤ (K \ S).card)
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hLcard
    have hmem : ∀ q ∈ ({a, b, c} : Finset V), q ∈ K ∧ q ∉ S := fun q hq =>
      Finset.mem_sdiff.mp (hLsub hq)
    have htri : IsTriangle G {a, b, c} :=
      isTriangle_of_isNClique (isNClique_triple
        (hadj a (hmem a (by simp)).1 b (hmem b (by simp)).1 hab)
        (hadj a (hmem a (by simp)).1 c (hmem c (by simp)).1 hac)
        (hadj b (hmem b (by simp)).1 c (hmem c (by simp)).1 hbc) hab hac hbc)
    obtain ⟨s, hs, hst⟩ := hmeets {a, b, c} htri
    exact (hmem s hst).2 hs
  obtain ⟨L, hLsub, hLcard⟩ := Finset.exists_subset_card_eq (s := K ∩ S) hKS
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hLcard
  have hmem : ∀ q ∈ ({a, b, c} : Finset V), q ∈ K ∧ q ∈ S := fun q hq =>
    Finset.mem_inter.mp (hLsub hq)
  -- three pairwise adjacent hubs
  have := Set.Finite.fintype
    (Set.Finite.ofFinset ({a, b, c} : Set V).toFinset (fun q => Set.mem_toFinset))
  have := (⟨⟨a, by simp⟩⟩ : Nonempty ↥(({a, b, c} : Set V)))
  have hadjh : ∀ q ∈ ({a, b, c} : Set V), ∀ r ∈ ({a, b, c} : Set V), q ≠ r → (hubGraph G S).Adj q r :=
    fun q hq r hr hqr =>
      hubGraphOn_adj ((hmem q (by simpa using hq)).2) ((hmem r (by simpa using hr)).2) hqr
        (Or.inl (hadj q (hmem q (by simpa using hq)).1 r (hmem r (by simpa using hr)).1 hqr))
  obtain ⟨⟨v, hv⟩, hleaf⟩ :=
    SimpleGraph.IsAcyclic.exists_adj_subsingleton (SimpleGraph.IsAcyclic.induce hacy ({a, b, c} : Set V))
      (S := Finset.univ) Finset.univ_nonempty (fun a' b' _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
      (finite_edgeSet_of_fintype _)
  have hadjI : ∀ (q r : ↥(({a, b, c} : Set V))), (q : V) ≠ r →
      ((hubGraph G S).induce ({a, b, c} : Set V)).Adj q r := by
    intro q r hqr
    exact SimpleGraph.induce_adj.mpr (hadjh q.1 q.2 r.1 r.2 hqr)
  have hb : b ∈ ({a, b, c} : Set V) := by simp
  have hc : c ∈ ({a, b, c} : Set V) := by simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with hv | hv | hv
  · have hva : a = v := hv.symm
    subst hva
    rcases hleaf.2 ⟨b, hb⟩ ⟨c, hc⟩ (hadjI _ _ hab) (hadjI _ _ hac) with hc' | hc' | hc'
    · exact hbc (congrArg Subtype.val hc')
    · exact hab (congrArg Subtype.val hc').symm
    · exact hac (congrArg Subtype.val hc').symm
  · have hvb : b = v := hv.symm
    subst hvb
    rcases hleaf.2 ⟨a, by simp⟩ ⟨c, hc⟩ (hadjI _ _ hab.symm) (hadjI _ _ hbc) with hc' | hc' | hc'
    · exact hac (congrArg Subtype.val hc')
    · exact hab (congrArg Subtype.val hc')
    · exact hbc (congrArg Subtype.val hc').symm
  · have hvc : c = v := hv.symm
    subst hvc
    rcases hleaf.2 ⟨a, by simp⟩ ⟨b, hb⟩ (hadjI _ _ hac.symm) (hadjI _ _ hbc.symm) with hc' | hc' | hc'
    · exact hab (congrArg Subtype.val hc')
    · exact hac (congrArg Subtype.val hc')
    · exact hbc (congrArg Subtype.val hc')

end Book167

end
