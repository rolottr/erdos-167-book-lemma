module

public import TwoHub

/-!
# Tuza's inequality for three vertices meeting every triangle, one of them forming no diamond with
# either of the other two

For every finite simple graph `G` with three distinct vertices `u`, `v`, `w` that meet every triangle
and such that no edge of `G` whose two ends are adjacent to `u` and different from `v` and `w` has
both its ends adjacent to `v`, or both its ends adjacent to `w` (`HubTriple G u v w`), `tau G ≤ 2 * nu G`.

The proof peels `u` off the Two-Hub Theorem for the pair `v`, `w`.  Put `Nu = N(u) ∖ {v, w}` and let
`Eu` be the edges of `G` with both ends in `Nu`.  By the hypothesis, an edge of `Eu` lies in a
triangle with `u`, and in no triangle containing `v` or `w`.

* Let `M` be a largest matching among the edges of `Eu` (`mu`, `mu_spec`).  Every edge of `Eu` lies
  in `M` or has an end on `M` (`no_add`).
* Let `G' = peeled G u v w M` be `G` without the edges of `Eu` and without the edges from `u` to the
  ends of `M`.  A triangle of `G'` avoiding `v` and `w` would be `uxy` with `x, y ∈ Nu`, so `xy` is
  an edge of `Eu` and not an edge of `G'`: `v`, `w` meet every triangle of `G'` (`peeled_hubPair`).
* A packing `T` of `G'`, together with the triangles `{u} ∪ e`, `e ∈ M`, is a packing of `G` of size
  `|T| + |M|` (`isTrianglePacking_packing`): every edge of such a triangle is deleted, so no triangle
  of `T` contains it.  So if `k` bounds the sizes of the packings of `G`, then `k - |M|` bounds the
  sizes of the packings of `G'`.
* The Two-Hub Theorem for the pair `v`, `w` in `G'` gives a cover `X'` of the triangles of `G'` with
  at most `2 * (k - |M|)` edges (`two_hub_cover_le`).  Together with the `2 * |M|` spokes `ux`, `x`
  an end of `M`, it meets every triangle of `G` (`cover_meets`).  A triangle of `G` that is not a
  triangle of `G'` has an edge of `Eu` or an edge `ux` with `x` an end of `M`.  In the first case its
  third vertex is `u`: it cannot be `v` or `w`, since the edge would then have both ends adjacent to
  `v`, or to `w`; and the edge lies in `M` or has an end on `M`, so the spoke at an end of the edge
  that lies on `M` meets the triangle.  In the second case the spoke `ux` meets it.
* The cover `X' ∪ endSpokes u M` has at most `2 * (k - |M|) + 2 * |M| ≤ 2 * k` edges (`cover_le`),
  since the matching `M` has `2 * |M|` ends.

The class contains every graph with two vertices `v`, `w` meeting every triangle
(`hubTriple_of_hubPair`): for every further vertex `u`, no edge has both ends adjacent to `u` and
different from `v` and `w`, since such an edge would form with `u` a triangle avoiding `v` and `w`
(edges with an end in `{v, w}` are not subject to the condition on the edges at `u`).  So the
Two-Hub Theorem follows from this one on graphs with at least three vertices (`two_hub_of_three_hub`).
A second reading of the hypothesis (`hubTriple_of_no_K4`): if `u` is adjacent to `v` and to `w`
(with `v ≠ w`; `v` and `w` need not be adjacent), if `u`, `v`, `w` meet every triangle, and if no
4-clique contains `u` and `v` but not `w`, and none contains `u` and `w` but not `v`, then the
hypothesis holds.  Every such graph is K5-free (`K5_free_of_three_hubs_thm`).
This is an instance of the problem, not the problem: nothing here proves Tuza's inequality for
K5-free graphs in general, nor for all graphs with three vertices meeting every triangle.
-/

@[expose] public section

namespace Book167

open Classical SimpleGraph Relation Sum

universe u v

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Three hubs -/

/-- Three hubs: every triangle of `G` contains `u`, `v` or `w`; the three are distinct; and no edge
of `G` whose ends are both adjacent to `u` and different from `v` and `w` has both ends adjacent to
`v`, or both ends adjacent to `w`. -/
structure HubTriple (G : SimpleGraph V) (u v w : V) : Prop where
  u_ne_v : u ≠ v
  u_ne_w : u ≠ w
  v_ne_w : v ≠ w
  meets : ∀ t, IsTriangle G t → u ∈ t ∨ v ∈ t ∨ w ∈ t
  no_diamond_v : ∀ ⦃x y : V⦄, G.Adj x y → G.Adj u x → G.Adj u y → x ≠ v → y ≠ v → x ≠ w → y ≠ w →
      ¬ (G.Adj v x ∧ G.Adj v y)
  no_diamond_w : ∀ ⦃x y : V⦄, G.Adj x y → G.Adj u x → G.Adj u y → x ≠ v → y ≠ v → x ≠ w → y ≠ w →
      ¬ (G.Adj w x ∧ G.Adj w y)

/-! ## Triangles: the other two vertices, the third vertex -/

omit [Fintype V] in
/-- A vertex `p` of a triangle is, with two other vertices `x`, `y`, the whole triangle. -/
theorem exists_pair_of_mem_triangle {G : SimpleGraph V} {t : Finset V} (ht : IsTriangle G t)
    {p : V} (hp : p ∈ t) : ∃ x y : V, x ≠ y ∧ p ≠ x ∧ p ≠ y ∧ t = {p, x, y} := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht.1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨b, c, hbc, hab, hac, by ext q; simp⟩
  · exact
      ⟨a, c, hac, hab.symm, hbc, by ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
  · exact
      ⟨a, b, hab, hac.symm, hbc.symm, by ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩

omit [Fintype V] in
/-- Two distinct vertices `x`, `y` of a triangle have a third vertex `z` in it. -/
theorem exists_third_of_mem_triangle {G : SimpleGraph V} {t : Finset V} (ht : IsTriangle G t)
    {x y : V} (hx : x ∈ t) (hy : y ∈ t) (hxy : x ≠ y) :
    ∃ z : V, z ≠ x ∧ z ≠ y ∧ t = {x, y, z} ∧ G.Adj z x ∧ G.Adj z y := by
  have hsub : ({x, y} : Finset V) ⊆ t := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hx
    · exact hy
  have hcard : (t \ ({x, y} : Finset V)).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, ht.1, Finset.card_eq_two.mpr ⟨x, y, hxy, rfl⟩]
  obtain ⟨z, hz1⟩ := Finset.card_eq_one.mp hcard
  have hz : z ∈ t \ ({x, y} : Finset V) := by
    rw [hz1]
    exact Finset.mem_singleton_self z
  obtain ⟨hzt, hzxy⟩ := Finset.mem_sdiff.mp hz
  have hzx : z ≠ x := fun h => hzxy (by rw [h]; exact Finset.mem_insert_self x {y})
  have hzy : z ≠ y := fun h => hzxy (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
  refine ⟨z, hzx, hzy, ?_, ht.2 z hzt x hx hzx, ht.2 z hzt y hy hzy⟩
  ext a
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro ha
    by_cases hax : a = x
    · exact Or.inl hax
    by_cases hay : a = y
    · exact Or.inr (Or.inl hay)
    have ha1 : a ∈ t \ ({x, y} : Finset V) := Finset.mem_sdiff.mpr ⟨ha, fun h => by
      rcases Finset.mem_insert.mp h with h' | h'
      · exact hax h'
      · exact hay (Finset.mem_singleton.mp h')⟩
    rw [hz1] at ha1
    exact Or.inr (Or.inr (Finset.mem_singleton.mp ha1))
  · rintro (rfl | rfl | rfl)
    · exact hx
    · exact hy
    · exact hzt

/-! ## The edges at `u` -/

/-- The vertices adjacent to `u`, other than `v` and `w`. -/
noncomputable def Nu (G : SimpleGraph V) (u v w : V) : Finset V :=
  Finset.univ.filter (fun x => G.Adj u x ∧ x ≠ v ∧ x ≠ w)

theorem mem_Nu {G : SimpleGraph V} {u v w x : V} :
    x ∈ Nu G u v w ↔ (G.Adj u x ∧ x ≠ v ∧ x ≠ w) := by simp [Nu]

/-- The edges of `G` with both ends in `Nu G u v w`. -/
noncomputable def Eu (G : SimpleGraph V) (u v w : V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ Nu G u v w)

theorem Eu_subset {G : SimpleGraph V} {u v w : V} : Eu G u v w ⊆ G.edgeFinset :=
  Finset.filter_subset _ _

theorem mem_Eu {G : SimpleGraph V} {u v w : V} {e : Sym2 V} :
    e ∈ Eu G u v w ↔ (e ∈ G.edgeFinset ∧ ∀ x ∈ e, x ∈ Nu G u v w) := Finset.mem_filter

/-- An edge of `Eu` is an edge of `G` whose ends are adjacent to `u` and different from `v`, `w`. -/
theorem adj_of_mem_Eu {G : SimpleGraph V} {u v w : V} {e : Sym2 V} (he : e ∈ Eu G u v w) :
    e ∈ G.edgeFinset ∧ ∀ x ∈ e, G.Adj u x ∧ x ≠ v ∧ x ≠ w := by
  obtain ⟨h1, h2⟩ := mem_Eu.mp he
  exact ⟨h1, fun x hx => mem_Nu.mp (h2 x hx)⟩

/-- The largest size of a matching among the edges of `Eu G u v w`. -/
noncomputable def mu (G : SimpleGraph V) (u v w : V) : ℕ :=
  sSup {n | ∃ M : Finset (Sym2 V), IsMatchingEdges M ∧ M ⊆ Eu G u v w ∧ M.card = n}

theorem mu_bdd (G : SimpleGraph V) (u v w : V) :
    ∃ c, ∀ a ∈ {n | ∃ M : Finset (Sym2 V), IsMatchingEdges M ∧ M ⊆ Eu G u v w ∧ M.card = n}, a ≤ c := by
  refine ⟨(Eu G u v w).card, fun n hn => ?_⟩
  obtain ⟨M, -, hsub, rfl⟩ := hn
  exact Finset.card_le_card hsub

theorem mu_spec (G : SimpleGraph V) (u v w : V) :
    ∃ M : Finset (Sym2 V), IsMatchingEdges M ∧ M ⊆ Eu G u v w ∧ M.card = mu G u v w := by
  have hne : {n | ∃ M : Finset (Sym2 V), IsMatchingEdges M ∧ M ⊆ Eu G u v w ∧ M.card = n}.Nonempty :=
    ⟨0, ∅, isMatchingEdges_empty, by simp, by simp⟩
  exact Nat.sSup_mem hne (mu_bdd G u v w)

theorem mu_le {G : SimpleGraph V} {u v w : V} {M : Finset (Sym2 V)} (hM : IsMatchingEdges M)
    (hsub : M ⊆ Eu G u v w) : M.card ≤ mu G u v w := by
  rw [mu, Nat.sSup_def (mu_bdd G u v w)]
  have hmem : M.card ∈ {n | ∃ M : Finset (Sym2 V), IsMatchingEdges M ∧ M ⊆ Eu G u v w ∧ M.card = n} :=
    ⟨M, hM, hsub, rfl⟩
  exact Nat.find_spec (mu_bdd G u v w) M.card hmem

/-- **Maximality.**  An edge of `Eu` lies in a largest matching `M` of `Eu`, or has an end on `M`. -/
theorem no_add {G : SimpleGraph V} {u v w : V} {M : Finset (Sym2 V)} (hM : IsMatchingEdges M)
    (hsub : M ⊆ Eu G u v w) (hmax : M.card = mu G u v w) {e : Sym2 V} (he : e ∈ Eu G u v w) :
    e ∈ M ∨ ∃ x ∈ e, x ∈ ends M := by
  by_cases heM : e ∈ M
  · exact Or.inl heM
  by_contra hcon
  have hall : ∀ x ∈ e, x ∉ ends M := fun x hx hxe => hcon (Or.inr ⟨x, hx, hxe⟩)
  have hsub' : insert e M ⊆ Eu G u v w := Finset.insert_subset he hsub
  have := mu_le (isMatchingEdges_insert' hM hall) hsub'
  rw [Finset.card_insert_of_notMem heM, hmax] at this
  omega

/-- Every end of a matching inside `Eu` is adjacent to `u` and different from `v` and `w`. -/
theorem ends_subset_Nu {G : SimpleGraph V} {u v w : V} {M : Finset (Sym2 V)} (hsub : M ⊆ Eu G u v w) :
    ends M ⊆ Nu G u v w := by
  intro x hx
  obtain ⟨e, he, hxe⟩ := mem_ends.mp hx
  exact (mem_Eu.mp (hsub he)).2 x hxe

omit [Fintype V] [DecidableEq V] in
theorem ne_u_of_mem_Eu {G : SimpleGraph V} {u v w : V} {e : Sym2 V} {x : V} (hx : x ∈ e)
    (he : ∀ x ∈ e, G.Adj u x ∧ x ≠ v ∧ x ≠ w) : x ≠ u :=
  (G.ne_of_adj (he x hx).1).symm

/-! ## The peeled graph -/

/-- The deleted edges: those of `Eu G u v w`, and the edges from `u` to an end of `M`. -/
def deleted (G : SimpleGraph V) (u v w : V) (M : Finset (Sym2 V)) : Set (Sym2 V) :=
  {e | e ∈ Eu G u v w ∨ ∃ x ∈ ends M, e = s(u, x)}

theorem mem_deleted {G : SimpleGraph V} {u v w : V} {M : Finset (Sym2 V)} {e : Sym2 V} :
    e ∈ deleted G u v w M ↔ (e ∈ Eu G u v w ∨ ∃ x ∈ ends M, e = s(u, x)) := Iff.rfl

/-- The graph `G` without the edges of `deleted G u v w M`. -/
def peeled (G : SimpleGraph V) (u v w : V) (M : Finset (Sym2 V)) : SimpleGraph V :=
  G.deleteEdges (deleted G u v w M)

theorem peeled_le (G : SimpleGraph V) (u v w : V) (M : Finset (Sym2 V)) : peeled G u v w M ≤ G := by
  unfold peeled
  exact SimpleGraph.deleteEdges_le _

theorem peeled_adj {G : SimpleGraph V} {u v w : V} {M : Finset (Sym2 V)} {a b : V} :
    (peeled G u v w M).Adj a b ↔ (G.Adj a b ∧ s(a, b) ∉ deleted G u v w M) := by
  unfold peeled
  exact SimpleGraph.deleteEdges_adj

theorem isTriangle_peeled {G : SimpleGraph V} {u v w : V} {M : Finset (Sym2 V)} {t : Finset V}
    (ht : IsTriangle (peeled G u v w M) t) : IsTriangle G t :=
  ⟨ht.1, fun x hx y hy hxy => (peeled_adj.mp (ht.2 x hx y hy hxy)).1⟩

/-- No edge of a triangle of the peeled graph is deleted. -/
theorem not_deleted_of_peeled {G : SimpleGraph V} {u v w : V} {M : Finset (Sym2 V)} {t : Finset V}
    (ht : IsTriangle (peeled G u v w M) t) {x y : V} (hx : x ∈ t) (hy : y ∈ t) (hxy : x ≠ y) :
    s(x, y) ∉ deleted G u v w M :=
  (peeled_adj.mp (ht.2 x hx y hy hxy)).2

/-- **The pair `v`, `w` meets every triangle of the peeled graph.** -/
theorem peeled_hubPair {G : SimpleGraph V} {u v w : V} (hp : HubTriple G u v w)
    (M : Finset (Sym2 V)) : HubPair (peeled G u v w M) v w := by
  rintro t ht
  by_contra hcon
  have hv : v ∉ t := fun h => hcon (Or.inl h)
  have hw : w ∉ t := fun h => hcon (Or.inr h)
  have hu : u ∈ t := by
    rcases hp.meets t (isTriangle_peeled ht) with h | h | h
    · exact h
    · exact absurd h hv
    · exact absurd h hw
  obtain ⟨x, y, hxy, hux, huy, rfl⟩ := exists_pair_of_mem_triangle ht hu
  have humem : u ∈ ({u, x, y} : Finset V) := Finset.mem_insert_self u {x, y}
  have hxmem : x ∈ ({u, x, y} : Finset V) := Finset.mem_insert_of_mem (Finset.mem_insert_self x {y})
  have hymem : y ∈ ({u, x, y} : Finset V) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
  have hadj_ux : G.Adj u x := (peeled_adj.mp (ht.2 u humem x hxmem hux)).1
  have hadj_uy : G.Adj u y := (peeled_adj.mp (ht.2 u humem y hymem huy)).1
  have hadj_xy : G.Adj x y := (peeled_adj.mp (ht.2 x hxmem y hymem hxy)).1
  have hxv : x ≠ v := fun h => hv (by simp [h])
  have hyv : y ≠ v := fun h => hv (by simp [h])
  have hxw : x ≠ w := fun h => hw (by simp [h])
  have hyw : y ≠ w := fun h => hw (by simp [h])
  have he : s(x, y) ∈ Eu G u v w :=
    mem_Eu.mpr ⟨adj_edge_mem (G := G) hadj_xy, fun z hz => by
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact mem_Nu.mpr ⟨hadj_ux, hxv, hxw⟩
      · exact mem_Nu.mpr ⟨hadj_uy, hyv, hyw⟩⟩
  exact not_deleted_of_peeled ht hxmem hymem hxy (mem_deleted.mpr (Or.inl he))

/-! ## The cover -/

/-- The spokes from `u` to the ends of `M`. -/
noncomputable def endSpokes (u : V) (M : Finset (Sym2 V)) : Finset (Sym2 V) :=
  (ends M).image (fun x => s(u, x))

theorem endSpokes_subset {G : SimpleGraph V} {u v w : V} {M : Finset (Sym2 V)}
    (hsub : M ⊆ Eu G u v w) : endSpokes u M ⊆ G.edgeFinset := by
  intro e he
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
  exact adj_edge_mem (G := G) (mem_Nu.mp (ends_subset_Nu hsub hx)).1

omit [Fintype V] in
theorem mem_endSpokes {u : V} {M : Finset (Sym2 V)} {x : V} (hx : x ∈ ends M) :
    s(u, x) ∈ endSpokes u M := Finset.mem_image.mpr ⟨x, hx, rfl⟩

/-- **The cover of the peeled graph together with the spokes at the ends of `M` meets every triangle
of `G`.** -/
theorem cover_meets {G : SimpleGraph V} {u v w : V} (hp : HubTriple G u v w) {M : Finset (Sym2 V)}
    (hM : IsMatchingEdges M) (hsub : M ⊆ Eu G u v w) (hmax : M.card = mu G u v w)
    {X' : Finset (Sym2 V)} (hX' : IsTriangleCover (peeled G u v w M) X') :
    ∀ t, IsTriangle G t → ∃ e ∈ X' ∪ endSpokes u M, EdgeIn e t := by
  intro t ht
  rcases Classical.em (∀ x ∈ t, ∀ y ∈ t, x ≠ y → (peeled G u v w M).Adj x y) with htri | htri
  · obtain ⟨e, he, hE⟩ := hX'.2 t ⟨ht.1, htri⟩
    exact ⟨e, Finset.mem_union_left _ he, hE⟩
  · -- some edge of the triangle is not an edge of the peeled graph
    obtain ⟨x, hx, y, hy, hxy, hadj⟩ :
        ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ ¬ (peeled G u v w M).Adj x y := by
      apply Classical.byContradiction
      intro hcon
      apply htri
      intro x hx y hy hxy
      apply Classical.byContradiction
      intro h
      exact hcon ⟨x, hx, y, hy, hxy, h⟩
    have hdel : s(x, y) ∈ deleted G u v w M := by
      rcases Classical.em (s(x, y) ∈ deleted G u v w M) with h | h
      · exact h
      · exact absurd (peeled_adj.mpr ⟨ht.2 x hx y hy hxy, h⟩) hadj
    rcases mem_deleted.mp hdel with hE | ⟨z, hz, hz'⟩
    · -- the edge `xy` lies in `Eu`
      obtain ⟨p, -, -, hteq, hadj_px, hadj_py⟩ := exists_third_of_mem_triangle ht hx hy hxy
      obtain ⟨-, hEN⟩ := adj_of_mem_Eu hE
      have hxv : x ≠ v := (hEN x mem_l).2.1
      have hxw : x ≠ w := (hEN x mem_l).2.2
      have hyv : y ≠ v := (hEN y mem_r).2.1
      have hyw : y ≠ w := (hEN y mem_r).2.2
      have hGxy : G.Adj x y := ht.2 x hx y hy hxy
      have hmeet : u ∈ ({x, y, p} : Finset V) ∨ v ∈ ({x, y, p} : Finset V) ∨
          w ∈ ({x, y, p} : Finset V) := by
        rw [← hteq]
        exact hp.meets t ht
      -- the third vertex `p` is `u`: not `v` or `w`, by the hypothesis on the edges at `u`
      have hup : u = p := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmeet
        rcases hmeet with h | h | h
        · rcases h with h | h | h
          · exact absurd h (G.ne_of_adj (hEN x mem_l).1)
          · exact absurd h (G.ne_of_adj (hEN y mem_r).1)
          · exact h
        · rcases h with h | h | h
          · exact absurd h.symm hxv
          · exact absurd h.symm hyv
          · exact (hp.no_diamond_v hGxy (hEN x mem_l).1 (hEN y mem_r).1 hxv hyv hxw hyw
              ⟨by rw [h]; exact hadj_px, by rw [h]; exact hadj_py⟩).elim
        · rcases h with h | h | h
          · exact absurd h.symm hxw
          · exact absurd h.symm hyw
          · exact (hp.no_diamond_w hGxy (hEN x mem_l).1 (hEN y mem_r).1 hxv hyv hxw hyw
              ⟨by rw [h]; exact hadj_px, by rw [h]; exact hadj_py⟩).elim
      have hends : ∃ q, q ∈ s(x, y) ∧ q ∈ ends M := by
        rcases no_add hM hsub hmax hE with hM' | hq
        · exact ⟨x, mem_l, mem_of_mem_edge hM' mem_l⟩
        · obtain ⟨q, hq1, hq2⟩ := hq
          exact ⟨q, hq1, hq2⟩
      obtain ⟨q, hq, hqM⟩ := hends
      have hqt : q ∈ ({x, y, p} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases Sym2.mem_iff.mp hq with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      refine ⟨s(u, q), Finset.mem_union_right _ (mem_endSpokes hqM), ?_⟩
      -- the triangle is `t = {x, y, p}` with third vertex `p = u`; `u` and `q` are in it
      intro r hr
      rcases Sym2.mem_iff.mp hr with hru | hrq
      · rw [hru, hup, hteq]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self p))
      · rw [hrq, hteq]
        exact hqt
    · -- the deleted edge is the spoke `uz`
      rcases eq_swap_or_eq hz' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨s(u, z), Finset.mem_union_right _ (mem_endSpokes hz), ?_⟩
        intro r hr
        rcases Sym2.mem_iff.mp hr with hru | hrz
        · rw [hru, ← h1]
          exact hx
        · rw [hrz, ← h2]
          exact hy
      · refine ⟨s(u, z), Finset.mem_union_right _ (mem_endSpokes hz), ?_⟩
        intro r hr
        rcases Sym2.mem_iff.mp hr with hru | hrz
        · rw [hru, ← h2]
          exact hy
        · rw [hrz, ← h1]
          exact hx

/-! ## The packing -/

/-- Every edge of a triangle `{u} ∪ e` with `e ∈ M` is deleted. -/
theorem deleted_of_mem_hubTriple {G : SimpleGraph V} {u v w : V} {M : Finset (Sym2 V)}
    (hsub : M ⊆ Eu G u v w) {e : Sym2 V} (he : e ∈ M) {p q : V} (hp : p ∈ hubTriple u e)
    (hq : q ∈ hubTriple u e) (hpq : p ≠ q) : s(p, q) ∈ deleted G u v w M := by
  simp only [hubTriple, Finset.mem_insert, Sym2.mem_toFinset] at hp hq
  rcases hp with rfl | hp
  · rcases hq with rfl | hq
    · exact absurd rfl hpq
    · exact mem_deleted.mpr (Or.inr ⟨q, mem_of_mem_edge he hq, rfl⟩)
  · rcases hq with rfl | hq
    · exact mem_deleted.mpr (Or.inr ⟨p, mem_of_mem_edge he hp, Sym2.eq_swap⟩)
    · have hpq' : s(p, q) ∈ M := by rw [eq_of_mem_mem hp hq hpq]; exact he
      exact mem_deleted.mpr (Or.inl (hsub hpq'))

/-- **A packing of the peeled graph, with the triangles `{u} ∪ e`, `e ∈ M`, is a packing of `G` of
size `|T| + |M|`.** -/
theorem isTrianglePacking_packing {G : SimpleGraph V} {u v w : V} {M : Finset (Sym2 V)}
    (hM : IsMatchingEdges M) (hsub : M ⊆ Eu G u v w) {T : Finset (Finset V)}
    (hT : (peeled G u v w M).IsTrianglePacking T) :
    G.IsTrianglePacking (T ∪ M.image (hubTriple u)) ∧
      (T ∪ M.image (hubTriple u)).card = T.card + M.card := by
  have hnot : ∀ e ∈ M, ∀ x ∈ e, x ≠ u :=
    fun e he x hx => ne_u_of_mem_Eu hx ((adj_of_mem_Eu (hsub he)).2)
  have hcl : ∀ e ∈ M, G.IsNClique 3 (hubTriple u e) := fun e he =>
    isNClique_hubTriple (Eu_subset (hsub he)) (fun x hx => ((adj_of_mem_Eu (hsub he)).2 x hx).1)
  have hdisj : Disjoint T (M.image (hubTriple u)) := by
    rw [Finset.disjoint_left]
    intro t ht ht'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht'
    obtain ⟨a, b, rfl, hab⟩ := exists_endpoints (Eu_subset (hsub he))
    have ha : a ∈ hubTriple u s(a, b) := Finset.mem_insert_of_mem (Sym2.mem_toFinset.mpr mem_l)
    have hb : b ∈ hubTriple u s(a, b) := Finset.mem_insert_of_mem (Sym2.mem_toFinset.mpr mem_r)
    have hdel : s(a, b) ∈ deleted G u v w M :=
      deleted_of_mem_hubTriple hsub he ha hb hab
    exact not_deleted_of_peeled (isTriangle_of_isNClique (hT.1 _ ht)) ha hb hab hdel
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · exact (hT.1 t ht).mono (peeled_le G u v w M)
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht
      exact hcl e he
  · intro s hs t ht hne
    rcases Finset.mem_union.mp hs with hs | hs
    · rcases Finset.mem_union.mp ht with ht | ht
      · exact hT.2 (Finset.mem_coe.mpr hs) (Finset.mem_coe.mpr ht) hne
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht
        have hst : IsTriangle (peeled G u v w M) s := isTriangle_of_isNClique (hT.1 s hs)
        refine Finset.card_le_one.mpr fun p hp q hq => ?_
        by_contra hpq
        exact absurd (deleted_of_mem_hubTriple hsub he (Finset.mem_inter.mp hp).2 (Finset.mem_inter.mp hq).2 hpq)
          (not_deleted_of_peeled hst (Finset.mem_inter.mp hp).1 (Finset.mem_inter.mp hq).1 hpq)
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
      rcases Finset.mem_union.mp ht with ht | ht
      · have htt : IsTriangle (peeled G u v w M) t := isTriangle_of_isNClique (hT.1 t ht)
        refine Finset.card_le_one.mpr fun p hp q hq => ?_
        by_contra hpq
        exact absurd (deleted_of_mem_hubTriple hsub he (Finset.mem_inter.mp hp).1 (Finset.mem_inter.mp hq).1 hpq)
          (not_deleted_of_peeled htt (Finset.mem_inter.mp hp).2 (Finset.mem_inter.mp hq).2 hpq)
      · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ht
        exact hubTriple_inter_same hM u he hf (fun h => hne (by rw [h])) (hnot e he) (hnot f hf)
  · rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn]
    exact fun e he e' he' hEq => hubTriple_inj u (hnot e he) (hnot e' he') hEq

/-! ## The theorem -/

/-- **Three-Hub Theorem, in the shape with a bound on the packings.**  For every bound `k` on the
sizes of the triangle packings of `G`, there is a triangle cover of `G` of size at most `2 * k`: the
cover of the peeled graph given by the Two-Hub Theorem, with the spokes from `u` to the ends of `M`. -/
theorem cover_le {G : SimpleGraph V} {u v w : V} (hp : HubTriple G u v w) {k : ℕ}
    (hk : ∀ T, G.IsTrianglePacking T → T.card ≤ k) :
    ∃ X : Finset (Sym2 V), IsTriangleCover G X ∧ X.card ≤ 2 * k := by
  obtain ⟨M, hM, hsub, hmax⟩ := mu_spec G u v w
  have key : ∀ T : Finset (Finset V), (peeled G u v w M).IsTrianglePacking T → T.card + M.card ≤ k := by
    intro T hT
    obtain ⟨hP, hcard⟩ := isTrianglePacking_packing hM hsub hT
    have := hk _ hP
    rw [hcard] at this
    exact this
  have hk' : ∀ T : Finset (Finset V), (peeled G u v w M).IsTrianglePacking T → T.card ≤ k - M.card := by
    intro T hT
    have := key T hT
    omega
  obtain ⟨X', hX', hcard⟩ := two_hub_cover_le hp.v_ne_w (peeled_hubPair hp M) hk'
  refine ⟨X' ∪ endSpokes u M, ⟨?_, cover_meets hp hM hsub hmax hX'⟩, ?_⟩
  · refine Finset.union_subset ?_ (endSpokes_subset hsub)
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
        exact SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet G).mpr
          ((peeled_adj.mp ((SimpleGraph.mem_edgeSet (peeled G u v w M)).mp
            (SimpleGraph.mem_edgeFinset.mp (hX'.1 he)))).1))
  · have h1 := Finset.card_union_le X' (endSpokes u M)
    have h2 : (endSpokes u M).card ≤ (ends M).card := Finset.card_image_le
    have h3 : (ends M).card = 2 * M.card := card_ends hM (hsub.trans (Eu_subset (G := G)))
    have hMk : M.card ≤ k := by
      simpa using key ∅ ⟨fun t ht => absurd ht (Finset.notMem_empty t), fun s hs _ _ _ => absurd hs (Finset.notMem_empty s)⟩
    omega

/-- **Three-Hub Theorem.**  If three distinct vertices `u`, `v`, `w` meet every triangle of `G` and
no edge of `G` with both ends adjacent to `u` (and different from `v` and `w`) has both ends adjacent
to `v`, or both ends adjacent to `w`, then `tau G ≤ 2 * nu G`. -/
theorem three_hub_thm {G : SimpleGraph V} {u v w : V} (hp : HubTriple G u v w) :
    tau G ≤ 2 * nu G := by
  obtain ⟨X, hX, hcard⟩ := cover_le hp (fun T hT => le_nu hT)
  exact le_trans (tau_le hX) (by omega)

/-- **The upstream shape.**  The statement of `Erdos167.erdos_167` holds for every graph `G` with
three vertices `u`, `v`, `w` as in `three_hub_thm`: if every triangle packing of `G` has at most `k`
members, `G` can be made triangle-free by deleting at most `2 * k` edges. -/
theorem three_hub_erdos_167_thm {G : SimpleGraph V} {u v w : V} (hp : HubTriple G u v w)
    (k : ℕ) (hk : ∀ T, G.IsTrianglePacking T → T.card ≤ k) :
    G.CanBeMadeTriangleFree (2 * k) := by
  obtain ⟨X, hX, hcard⟩ := cover_le hp hk
  exact canBeMadeTriangleFree_of_cover hX hcard

/-! ## Readings of the hypothesis -/

omit [Fintype V] in
/-- Four pairwise adjacent distinct vertices form a 4-clique. -/
theorem isNClique_four {G : SimpleGraph V} {a b c d : V} (hab : G.Adj a b) (hac : G.Adj a c)
    (had : G.Adj a d) (hbc : G.Adj b c) (hbd : G.Adj b d) (hcd : G.Adj c d)
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) :
    G.IsNClique 4 ({a, b, c, d} : Finset V) := by
  refine ⟨?_, Finset.card_eq_four.mpr ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, rfl⟩⟩
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact hab
  · exact hac
  · exact had
  · exact SimpleGraph.Adj.symm hab
  · exact absurd rfl hxy
  · exact hbc
  · exact hbd
  · exact SimpleGraph.Adj.symm hac
  · exact SimpleGraph.Adj.symm hbc
  · exact absurd rfl hxy
  · exact hcd
  · exact SimpleGraph.Adj.symm had
  · exact SimpleGraph.Adj.symm hbd
  · exact SimpleGraph.Adj.symm hcd
  · exact absurd rfl hxy

omit [Fintype V] in
/-- A second reading of the hypothesis, in terms of 4-cliques: if `u` is adjacent to `v` and to `w`
(with `v ≠ w`; `v` and `w` themselves need not be adjacent), if `u`, `v`, `w` meet every triangle,
and if no 4-clique contains `u` and `v` but not `w`, and no 4-clique contains `u` and `w` but not
`v`, then the hypothesis of the Three-Hub Theorem holds. -/
theorem hubTriple_of_no_K4 {G : SimpleGraph V} {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w)
    (hvw : v ≠ w) (hmeets : ∀ t, IsTriangle G t → u ∈ t ∨ v ∈ t ∨ w ∈ t)
    (hv : ∀ K : Finset V, G.IsNClique 4 K → u ∈ K → v ∈ K → w ∈ K)
    (hw : ∀ K : Finset V, G.IsNClique 4 K → u ∈ K → w ∈ K → v ∈ K) :
    HubTriple G u v w := by
  have huv' : u ≠ v := G.ne_of_adj huv
  have huw' : u ≠ w := G.ne_of_adj huw
  refine ⟨huv', huw', hvw, hmeets, ?_, ?_⟩
  · intro x y hxy hux huy hxv hyv hxw hyw
    rintro ⟨hvx, hvy⟩
    have hmem : w ∈ ({u, v, x, y} : Finset V) :=
      hv {u, v, x, y} (isNClique_four huv hux huy hvx hvy hxy huv' (G.ne_of_adj hux) (G.ne_of_adj huy)
        hxv.symm hyv.symm (G.ne_of_adj hxy))
        (Finset.mem_insert_self u {v, x, y})
        (Finset.mem_insert_of_mem (Finset.mem_insert_self v {x, y}))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · exact huw' h.symm
    · exact hvw h.symm
    · exact hxw h.symm
    · exact hyw h.symm
  · intro x y hxy hux huy hxv hyv hxw hyw
    rintro ⟨hwx, hwy⟩
    have hmem : v ∈ ({u, w, x, y} : Finset V) :=
      hw {u, w, x, y} (isNClique_four huw hux huy hwx hwy hxy huw' (G.ne_of_adj hux) (G.ne_of_adj huy)
        hxw.symm hyw.symm (G.ne_of_adj hxy))
        (Finset.mem_insert_self u {w, x, y})
        (Finset.mem_insert_of_mem (Finset.mem_insert_self w {x, y}))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · exact huv' h.symm
    · exact hvw h
    · exact hxv h.symm
    · exact hyv h.symm

/-- **Three-Hub Theorem in terms of 4-cliques.**  If `u` is adjacent to `v` and to `w` (with `v ≠ w`;
`v` and `w` themselves need not be adjacent), if `u`, `v`, `w` meet every triangle, and no 4-clique
contains `u` and `v` but not `w`, or `u` and `w` but not `v`, then `tau G ≤ 2 * nu G`. -/
theorem three_hub_k4_thm {G : SimpleGraph V} {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w)
    (hvw : v ≠ w) (hmeets : ∀ t, IsTriangle G t → u ∈ t ∨ v ∈ t ∨ w ∈ t)
    (hv : ∀ K : Finset V, G.IsNClique 4 K → u ∈ K → v ∈ K → w ∈ K)
    (hw : ∀ K : Finset V, G.IsNClique 4 K → u ∈ K → w ∈ K → v ∈ K) :
    tau G ≤ 2 * nu G :=
  three_hub_thm (hubTriple_of_no_K4 huv huw hvw hmeets hv hw)

omit [Fintype V] in
/-- Every graph with two vertices `v`, `w` meeting every triangle is of the three-hub kind for every
further vertex `u`: no edge has both ends adjacent to `u` and different from `v` and `w`, since such
an edge would form with `u` a triangle avoiding `v` and `w`. -/
theorem hubTriple_of_hubPair {G : SimpleGraph V} {u v w : V} (hp : HubPair G v w) (huv : u ≠ v)
    (huw : u ≠ w) (hvw : v ≠ w) : HubTriple G u v w := by
  have key : ∀ ⦃x y : V⦄, G.Adj x y → G.Adj u x → G.Adj u y → x ≠ v → y ≠ v → x ≠ w → y ≠ w →
      False := by
    intro x y hxy hux huy hxv hyv hxw hyw
    have htri : IsTriangle G {u, x, y} :=
      isTriangle_of_isNClique (isNClique_triple hux huy hxy (G.ne_of_adj hux) (G.ne_of_adj huy)
        (G.ne_of_adj hxy))
    rcases hp {u, x, y} htri with h | h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h
      · exact huv h.symm
      · exact hxv h.symm
      · exact hyv h.symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h
      · exact huw h.symm
      · exact hxw h.symm
      · exact hyw h.symm
  refine ⟨huv, huw, hvw, fun t ht => (hp t ht).elim (fun h => Or.inr (Or.inl h))
    (fun h => Or.inr (Or.inr h)), ?_, ?_⟩
  · intro x y hxy hux huy hxv hyv hxw hyw h
    exact key hxy hux huy hxv hyv hxw hyw
  · intro x y hxy hux huy hxv hyv hxw hyw h
    exact key hxy hux huy hxv hyv hxw hyw

omit [Fintype V] in
/-- **Every such graph is K5-free.**  A 5-clique either contains the three hubs, and then its two
other vertices `x`, `y` are adjacent to `u` and to `v`, contrary to the hypothesis for `u` and `v`;
or it has three vertices outside `{u, v, w}`, which form a triangle avoiding the three hubs. -/
theorem K5_free_of_three_hubs_thm {G : SimpleGraph V} {u v w : V} (hp : HubTriple G u v w) :
    G.CliqueFree 5 := by
  rintro K hK
  have hadj : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b := hK.isClique
  have hH : ({u, v, w} : Finset V).card = 3 :=
    Finset.card_eq_three.mpr ⟨u, v, w, hp.u_ne_v, hp.u_ne_w, hp.v_ne_w, rfl⟩
  have hcard : (K \ ({u, v, w} : Finset V)).card + (K ∩ ({u, v, w} : Finset V)).card = K.card :=
    Finset.card_sdiff_add_card_inter K ({u, v, w} : Finset V)
  rw [hK.card_eq] at hcard
  have hsub : K ∩ ({u, v, w} : Finset V) ⊆ ({u, v, w} : Finset V) := Finset.inter_subset_right
  have hle := Finset.card_le_card hsub
  rw [hH] at hle
  by_cases h3 : 3 ≤ (K ∩ ({u, v, w} : Finset V)).card
  · have heq : K ∩ ({u, v, w} : Finset V) = ({u, v, w} : Finset V) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hKu : u ∈ K := by
      have hin : u ∈ K ∩ ({u, v, w} : Finset V) := by
        rw [heq]
        exact Finset.mem_insert_self u {v, w}
      exact (Finset.mem_inter.mp hin).1
    have hKv : v ∈ K := by
      have hin : v ∈ K ∩ ({u, v, w} : Finset V) := by
        rw [heq]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self v {w})
      exact (Finset.mem_inter.mp hin).1
    have hrest : (K \ ({u, v, w} : Finset V)).card = 2 := by omega
    obtain ⟨x, y, hxy, hrest'⟩ := Finset.card_eq_two.mp hrest
    have hx : x ∈ K \ ({u, v, w} : Finset V) := by
      rw [hrest']
      exact Finset.mem_insert_self x {y}
    have hy : y ∈ K \ ({u, v, w} : Finset V) := by
      rw [hrest']
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    -- a vertex of the clique outside `{u, v, w}` is none of the three hubs
    have hne : ∀ q ∈ ({u, v, w} : Finset V), ∀ r ∈ K \ ({u, v, w} : Finset V), r ≠ q := by
      intro q hq r hr h
      obtain ⟨-, hrH⟩ := Finset.mem_sdiff.mp hr
      exact hrH (by rw [h]; exact hq)
    obtain ⟨hxK, -⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hyK, -⟩ := Finset.mem_sdiff.mp hy
    have hmemu : u ∈ ({u, v, w} : Finset V) := Finset.mem_insert_self u {v, w}
    have hmemv : v ∈ ({u, v, w} : Finset V) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_self v {w})
    have hmemw : w ∈ ({u, v, w} : Finset V) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
    exact hp.no_diamond_v (hadj x hxK y hyK hxy)
      (hadj u hKu x hxK (fun h => hne u hmemu x hx h.symm))
      (hadj u hKu y hyK (fun h => hne u hmemu y hy h.symm))
      (hne v hmemv x hx) (hne v hmemv y hy) (hne w hmemw x hx) (hne w hmemw y hy)
      ⟨hadj v hKv x hxK (fun h => hne v hmemv x hx h.symm),
        hadj v hKv y hyK (fun h => hne v hmemv y hy h.symm)⟩
  · -- three vertices of the clique outside `{u, v, w}` form a triangle avoiding the three hubs
    have hge : 3 ≤ (K \ ({u, v, w} : Finset V)).card := by omega
    obtain ⟨L, hLsub, hLcard⟩ :=
      Finset.exists_subset_card_eq (s := K \ ({u, v, w} : Finset V)) hge
    obtain ⟨a, b, c, hab, hac, hbc, hL'⟩ := Finset.card_eq_three.mp hLcard
    have hL : ∀ q ∈ ({a, b, c} : Finset V), q ∈ K ∧ q ∉ ({u, v, w} : Finset V) := by
      intro q hq
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp (hLsub (by rw [hL']; exact hq))
      exact ⟨h1, h2⟩
    have haK : a ∈ K := (hL a (Finset.mem_insert_self a {b, c})).1
    have hbK : b ∈ K := (hL b (Finset.mem_insert_of_mem (Finset.mem_insert_self b {c}))).1
    have hcK : c ∈ K :=
      (hL c (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c)))).1
    have htri : IsTriangle G {a, b, c} :=
      isTriangle_of_isNClique (isNClique_triple (hadj a haK b hbK hab) (hadj a haK c hcK hac)
        (hadj b hbK c hcK hbc) hab hac hbc)
    have hfalse : ∀ q : V, q ∈ ({a, b, c} : Finset V) → q ∈ ({u, v, w} : Finset V) → False := by
      intro q hq hq'
      exact (hL q hq).2 hq'
    rcases hp.meets {a, b, c} htri with h | h | h
    · exact hfalse u h (Finset.mem_insert_self u {v, w})
    · exact hfalse v h (Finset.mem_insert_of_mem (Finset.mem_insert_self v {w}))
    · exact hfalse w h
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))

/-- **The Two-Hub Theorem follows from the Three-Hub Theorem.**  For every further vertex `u` the
triple `(u, v, w)` is of the three-hub kind, since no edge has both ends adjacent to `u` and
different from `v` and `w`.  On fewer than three vertices there is no such `u`; such a graph has no
triangle. -/
theorem two_hub_of_three_hub {G : SimpleGraph V} {v w : V} (hvw : v ≠ w) (hp : HubPair G v w)
    (hcard : 3 ≤ Fintype.card V) : tau G ≤ 2 * nu G := by
  obtain ⟨K, -, hKc⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) (n := 3)
      (by rw [Finset.card_univ]; exact hcard)
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hKc
  have hpick : ∃ p ∈ ({a, b, c} : Finset V), p ≠ v ∧ p ≠ w := by
    apply Classical.byContradiction
    intro hcon
    have hsub : ({a, b, c} : Finset V) ⊆ {v, w} := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hpv : p = v
      · exact Or.inl hpv
      · exact Or.inr (Classical.byContradiction fun hpw => hcon ⟨p, hp, hpv, hpw⟩)
    have h3 : ({a, b, c} : Finset V).card = 3 := Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
    have h2 : ({v, w} : Finset V).card = 2 := Finset.card_eq_two.mpr ⟨v, w, hvw, rfl⟩
    have := Finset.card_le_card hsub
    omega
  obtain ⟨p, -, hp1, hp2⟩ := hpick
  exact three_hub_thm (hubTriple_of_hubPair hp hp1 hp2 hvw)

end Book167

end
