module

public import HubForest

/-!
# Tuza's inequality for hub sets that peel off one by one, with the edges between the hubs free

For every finite simple graph `G` with a set `S` of at least two vertices that meets every triangle
and peels off one by one in the sense of this module, `tau G ≤ 2 * nu G` (`hub_peel2_thm`).  Three
readings of the hypothesis are given, and every such graph is `K₅`-free.

The elimination order of version 0.4.0 (`HubPeel`) peeled a hub `w` only when `w` was adjacent to no
hub left but its partner `j`, and when no edge outside the hub set had both ends adjacent to `w` and
to a hub other than `j`.  The second condition is what the construction needs for the triangles
through an edge of the matching of the layer; the first was used for one triangle only (the triangle
`{w, z, s}` through a dropped spoke `w z`, with `s` a hub other than `j`).  Here that triangle is
excluded by the condition that, when `w` and `s` are adjacent, no edge outside the hub set lying in
a triangle with `w` touches `s` at all (`HubPeel2.step`, `noTouch`); for a hub `s` not adjacent to
`w` the condition of version 0.4.0 is kept, and it is enough (`noShared`).  So the edges between the
hubs play no role: a hub graph may have any cycles made of hub edges whose end hubs' triangles keep
apart.

* **Elimination orders with hub edges free** (`HubPeel2`, `hubPeel2_cover_le`, `hub_peel2_thm`).
  The construction at a step is that of `HubForest.lean` (`coverMeets2` is `coverMeets` with the
  hypothesis that `w` is adjacent to no other hub replaced by `noTouch`).  Every elimination order
  of version 0.4.0 is one of these (`hub_peel2_of_hub_peel_thm`), so the class of the Forest
  Theorem, and with it those of the Two-Hub and the Leaf-Peel Theorem, is contained in the class
  of this module; the class of the Three-Hub Theorem of version 0.3.0 neither contains it nor is
  contained in it.  Every graph with such an order is `K₅`-free (`K5_free_of_hub_peel2_thm`).
* **Common-Neighbour Forest Theorem** (`cmn_forest_hub_thm`).  Form the *common-neighbour graph*
  `cmnGraphOn G S` of the hubs: two distinct hubs are adjacent when some vertex is adjacent to both
  (a hub or not: a hub adjacent to two hubs is a common neighbour of them).  If it has no cycle, the
  hub set has an elimination order (`hubPeel2_of_isAcyclic_cmn`).  A hub edge between two hubs
  without a common neighbour is not an edge of the common-neighbour graph, so the hub graph of `S`
  may then have cycles made of such edges.  The case that no two hubs have a common neighbour at all
  (`no_cmn_hub_thm`) is a special case of this theorem and of the Forest Theorem of `HubForest.lean`:
  no hub is then adjacent to two others, so the hub graph has maximum degree at most 1 and no cycle.
* **Three hubs** (`hub_tri_peel_thm`).  Three vertices `w`, `j`, `r` meet every triangle and no
  vertex outside the triple is adjacent to both `w` and `r` (`HubTriPeel G w j r`): the hub edge
  `w r` may exist, and `w` and `j`, or `j` and `r`, may lie in 4-cliques or share edges.  When the
  other two pairs are adjacent in the hub graph, that of the triple is a cycle, which the Forest
  Theorem does not reach through the triple; the Leaf-Peel Theorem of version 0.4.0 does not reach
  it when the hub edge `w r` exists, and the Three-Hub Theorem of version 0.3.0 does not when both
  `w` and `j`, and `j` and `r`, share an edge.

This is an instance of the problem, not the problem: nothing here proves Tuza's inequality for
`K₅`-free graphs in general, nor for all graphs with three vertices meeting every triangle (three
hubs of which every two share an edge are not reached through that triple).
-/

@[expose] public section

namespace Book167

open Classical SimpleGraph Relation Sum

universe u v

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Elimination orders with hub edges free -/

/-- An elimination order of the hub set `S` with the edges between the hubs free: either `S = {a, b}`
and the two hubs meet every triangle (the Two-Hub Theorem); or `S = insert w S`, the hub `w` is
peeled with a partner `j ∈ S`, every triangle meets `w` or a hub of `S`, and for no hub `s` of `S`
other than `j` does an edge outside the hub set lying in a triangle with `w` have both ends adjacent
to `s` (`noShared`) or, when `w` and `s` are adjacent, touch `s` at all (`noTouch`); `N` is a largest
matching of the layer of `w` and `HubPeel2 (lpPeeled G w N) S`.  The hub `w` may be adjacent to any
number of the hubs of `S`. -/
inductive HubPeel2 : SimpleGraph V → Finset V → Prop
  | base (G : SimpleGraph V) {a b : V} (hab : a ≠ b) (meets : ∀ t, IsTriangle G t → a ∈ t ∨ b ∈ t) :
      HubPeel2 G {a, b}
  | step (G : SimpleGraph V) (w j : V) (S : Finset V) (hw : w ∉ S) (hj : j ∈ S)
      (meets : ∀ t, IsTriangle G t → w ∈ t ∨ ∃ s ∈ S, s ∈ t)
      (noShared : ∀ s ∈ S, s ≠ j → ∀ ⦃x y : V⦄, G.Adj x y → G.Adj w x → G.Adj w y →
          x ∉ insert w S → y ∉ insert w S → ¬ (G.Adj s x ∧ G.Adj s y))
      (noTouch : ∀ s ∈ S, s ≠ j → G.Adj w s → ∀ ⦃x y : V⦄, G.Adj x y → G.Adj w x → G.Adj w y →
          x ∉ insert w S → y ∉ insert w S → ¬ (G.Adj s x ∨ G.Adj s y))
      (N : Finset (Sym2 V)) (hN : IsMatchingEdges N) (hsub : N ⊆ layerEdges G w (insert w S))
      (hmax : N.card = lam G w (insert w S)) (rest : HubPeel2 (lpPeeled G w N) S) :
      HubPeel2 G (insert w S)

/-- From the second hypothesis of a step, on the hubs other than the partner: a hub `s` other than `j`
that is adjacent to `w` is adjacent to no end of `N`, since every end of `N` lies on an edge of the
layer of `w`. -/
theorem not_adj_of_noTouch {G : SimpleGraph V} {w j : V} {S : Finset V} {N : Finset (Sym2 V)}
    (hsub : N ⊆ layerEdges G w (insert w S))
    (hnoTouch : ∀ s ∈ S, s ≠ j → G.Adj w s → ∀ ⦃x y : V⦄, G.Adj x y → G.Adj w x → G.Adj w y →
        x ∉ insert w S → y ∉ insert w S → ¬ (G.Adj s x ∨ G.Adj s y))
    (s : V) (hs : s ∈ S) (hsj : s ≠ j) (hws : G.Adj w s) (z : V) (hz : z ∈ ends N) : ¬ G.Adj s z := by
  obtain ⟨e, he, hze⟩ := mem_ends.mp hz
  obtain ⟨a, b, rfl, _⟩ := exists_endpoints (layerEdges_subset (hsub he))
  have hla : G.Adj w a ∧ a ∉ insert w S := (mem_layerEdges.mp (hsub he)).2 a mem_l
  have hlb : G.Adj w b ∧ b ∉ insert w S := (mem_layerEdges.mp (hsub he)).2 b mem_r
  have hab : G.Adj a b :=
    (SimpleGraph.mem_edgeSet G).mp ((SimpleGraph.mem_edgeFinset (G := G)).mp (layerEdges_subset (hsub he)))
  have hres := hnoTouch s hs hsj hws hab hla.1 hlb.1 hla.2 hlb.2
  rcases Sym2.mem_iff.mp hze with hza | hzb
  · rw [hza]
    exact fun h => hres (Or.inl h)
  · rw [hzb]
    exact fun h => hres (Or.inr h)

/-- **The cover of the peeled graph, the kept spokes and `Y` meet every triangle of `G`, hub edges free.**  `D` is
the set of `j`-edges of the step (`dEdges`), `O` a set of ends of `N` containing a bound end of each
edge of `D` and at most one end of each edge of `N`, and `Y` consists of the spokes from `j` to the
ends in `O` when `w` and `j` are adjacent, and of `D` otherwise.  The hubs of `S` other than `j`
need not be non-adjacent to `w`: no edge outside the hub set lying in a triangle with `w` has both
ends adjacent to such a hub (`hnoShared`), and when `w` is adjacent to the hub, no such edge touches
it at all (`hnoTouch`; then it is adjacent to no end of `N`, `not_adj_of_noTouch`).  Adapted from
`coverMeets` of HubForest.lean. -/
theorem coverMeets2 {G : SimpleGraph V} {w j : V} {S : Finset V} {N X' D : Finset (Sym2 V)}
    (hmeets : ∀ t, IsTriangle G t → w ∈ t ∨ ∃ s ∈ S, s ∈ t) (hwS : w ∉ S) (hj : j ∈ S)
    (hsub : N ⊆ layerEdges G w (insert w S))
    (hD : ∀ e ∈ N, e ∈ D ↔ ((∀ x ∈ e, G.Adj j x) ∧ ∀ x ∈ e, s(j, x) ∉ X'))
    (hnoShared : ∀ s ∈ S, s ≠ j → ∀ ⦃x y : V⦄, G.Adj x y → G.Adj w x → G.Adj w y →
        x ∉ insert w S → y ∉ insert w S → ¬ (G.Adj s x ∧ G.Adj s y))
    (hnoTouch : ∀ s ∈ S, s ≠ j → G.Adj w s → ∀ ⦃x y : V⦄, G.Adj x y → G.Adj w x → G.Adj w y →
        x ∉ insert w S → y ∉ insert w S → ¬ (G.Adj s x ∨ G.Adj s y))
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
      · exact absurd (SimpleGraph.Adj.symm hadjzp)
          (not_adj_of_noTouch hsub hnoTouch p ((Finset.mem_insert.mp hpS).resolve_left hpw) hpj hadjwp z hzN)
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
theorem hubPeel2_cover_le {G : SimpleGraph V} {S : Finset V} (h : HubPeel2 G S) :
    ∀ {k : ℕ}, (∀ T, G.IsTrianglePacking T → T.card ≤ k) →
    ∃ X : Finset (Sym2 V), IsTriangleCover G X ∧ X.card ≤ 2 * k := by
  induction h with
  | base G hab meets =>
      intro k hk
      exact two_hub_cover_le hab meets hk
  | step G w j S hw hj hmeet hShared hTouch N hN hsub hmax rest ih =>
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
        exact coverMeets2 hmeet hw hj hsub
          (fun e he => ⟨fun h => ((hDmem e).mp h).2, fun h => (hDmem e).mpr ⟨he, h⟩⟩) hShared hTouch hX'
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


/-- **Tuza's inequality along an elimination order with hub edges free.** -/
theorem hub_peel2_thm {G : SimpleGraph V} {S : Finset V} (h : HubPeel2 G S) : tau G ≤ 2 * nu G := by
  obtain ⟨X, hX, hcard⟩ := hubPeel2_cover_le h (fun T hT => le_nu hT)
  exact le_trans (tau_le hX) (by omega)

/-- **The upstream shape.**  The statement of `Erdos167.erdos_167` holds for every graph with an
elimination order with hub edges free of one of its hub sets. -/
theorem hub_peel2_erdos_167_thm {G : SimpleGraph V} {S : Finset V} (h : HubPeel2 G S) (k : ℕ)
    (hk : ∀ T, G.IsTrianglePacking T → T.card ≤ k) : G.CanBeMadeTriangleFree (2 * k) := by
  obtain ⟨X, hX, hcard⟩ := hubPeel2_cover_le h hk
  exact canBeMadeTriangleFree_of_cover hX hcard

/-- **Every elimination order of version 0.4.0 is an elimination order with hub edges free.**  A hub
other than the partner is not adjacent to the hub peeled, so the second hypothesis of the step holds
for it for that reason; the first is that of version 0.4.0. -/
theorem hub_peel2_of_hub_peel_thm {G : SimpleGraph V} {S : Finset V} (h : HubPeel G S) : HubPeel2 G S := by
  induction h with
  | base G hab meets => exact HubPeel2.base G hab meets
  | step G w j S hw hj hmeet hShared hHub N hN hsub hmax rest ih =>
      refine HubPeel2.step G w j S hw hj hmeet hShared ?_ N hN hsub hmax ih
      intro s hs hsj hws _ _ _ _ _
      exact absurd hws (hHub s hs hsj)

/-! ## `K₅`-freeness -/

omit [Fintype V] in
/-- **A 5-clique has at least three vertices among the vertices of any set meeting every triangle.** -/
theorem three_of_cliqueFive {G : SimpleGraph V} {K T : Finset V} (hK : G.IsNClique 5 K)
    (hmeets : ∀ t, IsTriangle G t → ∃ s ∈ T, s ∈ t) : 3 ≤ (K ∩ T).card := by
  classical
  have hadj : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b := hK.isClique
  by_contra hc
  have hcard : (K \ T).card = K.card - (K ∩ T).card := by rw [Finset.card_sdiff, Finset.inter_comm]
  rw [hK.card_eq] at hcard
  obtain ⟨L, hLsub, hLcard⟩ := Finset.exists_subset_card_eq (s := K \ T) (by omega : 3 ≤ (K \ T).card)
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hLcard
  have hmem : ∀ q ∈ ({a, b, c} : Finset V), q ∈ K ∧ q ∉ T := fun q hq => Finset.mem_sdiff.mp (hLsub hq)
  have htri : IsTriangle G {a, b, c} :=
    isTriangle_of_isNClique (isNClique_triple
      (hadj a (hmem a (by simp)).1 b (hmem b (by simp)).1 hab)
      (hadj a (hmem a (by simp)).1 c (hmem c (by simp)).1 hac)
      (hadj b (hmem b (by simp)).1 c (hmem c (by simp)).1 hbc) hab hac hbc)
  obtain ⟨s, hs, hst⟩ := hmeets {a, b, c} htri
  exact (hmem s hst).2 hs

/-- **Every graph with an elimination order with hub edges free is `K₅`-free.**  A 5-clique `K` has at
least three vertices among the hubs; at a step, two of them are hubs left, and one of these, `s`, is
not the partner.  If an edge of `K` were deleted at the step, it would be an edge `a b` of `N`, whose
ends lie outside the hub set and are adjacent to `s` (the first hypothesis of the step); or a spoke
`w z` with `w ∈ K`, and `z` would be an end of `N` adjacent to the hub `s`, which is adjacent to `w`
(the second hypothesis, `not_adj_of_noTouch`).  Both are excluded.  So `K` is a 5-clique of the
peeled graph, and none exists there. -/
theorem K5_free_of_hub_peel2_thm {G : SimpleGraph V} {S : Finset V} (h : HubPeel2 G S) :
    G.CliqueFree 5 := by
  classical
  induction h with
  | @base G a b hab meets =>
      rintro K hK
      have h3 : 3 ≤ (K ∩ ({a, b} : Finset V)).card :=
        three_of_cliqueFive hK (fun t ht => by
          rcases meets t ht with hst | hst
          · exact ⟨a, by simp, hst⟩
          · exact ⟨b, by simp, hst⟩)
      have h2 : (K ∩ ({a, b} : Finset V)).card ≤ 2 := by
        calc (K ∩ ({a, b} : Finset V)).card ≤ ({a, b} : Finset V).card :=
              Finset.card_le_card Finset.inter_subset_right
          _ ≤ 2 := by
            simpa using Finset.card_insert_le (s := ({b} : Finset V)) (a := a)
      omega
  | step G w j S hw hj hmeet hShared hTouch N hN hsub hmax rest ih =>
      rintro K hK
      have hadj : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b := hK.isClique
      have h3 : 3 ≤ (K ∩ insert w S).card := by
        apply three_of_cliqueFive hK
        intro t ht
        rcases hmeet t ht with hw' | ⟨s, hs, hst⟩
        · exact ⟨w, Finset.mem_insert_self _ _, hw'⟩
        · exact ⟨s, Finset.mem_insert_of_mem hs, hst⟩
      have hsub' : K ∩ insert w S ⊆ (K ∩ S) ∪ {w} := by
        intro x hx
        have hxK : x ∈ K := (Finset.mem_inter.mp hx).1
        rcases Finset.mem_insert.mp (Finset.mem_inter.mp hx).2 with hc | hc
        · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hc)
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxK, hc⟩)
      have hKS : 2 ≤ (K ∩ S).card := by
        have hle : (K ∩ insert w S).card ≤ (K ∩ S).card + 1 :=
          le_trans (Finset.card_le_card hsub') (le_trans (Finset.card_union_le _ _) (by simp))
        omega
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hKS
      obtain ⟨s, hsS, hsK, hsj⟩ : ∃ s ∈ S, s ∈ K ∧ s ≠ j := by
        by_cases hpj : p = j
        · exact ⟨q, (Finset.mem_inter.mp hq).2, (Finset.mem_inter.mp hq).1, fun hc => hpq (hpj.trans hc.symm)⟩
        · exact ⟨p, (Finset.mem_inter.mp hp).2, (Finset.mem_inter.mp hp).1, hpj⟩
      have hws : w ≠ s := fun hc => hw (by rw [hc]; exact hsS)
      have hsz : ∀ z, z ∉ insert w S → s ≠ z := fun z hz hc => hz (by rw [← hc]; exact Finset.mem_insert_of_mem hsS)
      -- no edge of K is deleted at the step
      have hkeep : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → s(a, b) ∉ lpDeleted w N := by
        intro a ha b hb hab hdel
        rcases mem_lpDeleted.mp hdel with heN | ⟨z, hz, hz'⟩
        · have hla : G.Adj w a ∧ a ∉ insert w S := (mem_layerEdges.mp (hsub heN)).2 a mem_l
          have hlb : G.Adj w b ∧ b ∉ insert w S := (mem_layerEdges.mp (hsub heN)).2 b mem_r
          have hab' : G.Adj a b :=
            (SimpleGraph.mem_edgeSet G).mp ((SimpleGraph.mem_edgeFinset (G := G)).mp (layerEdges_subset (hsub heN)))
          exact hShared s hsS hsj hab' hla.1 hlb.1 hla.2 hlb.2
            ⟨hadj s hsK a ha (hsz a hla.2), hadj s hsK b hb (hsz b hlb.2)⟩
        · have hzend : G.Adj w z ∧ z ∉ insert w S := adj_of_mem_ends hsub hz
          have hwK : w ∈ K := by
            rcases eq_swap_or_eq hz' with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · subst h1
              assumption
            · subst h2
              assumption
          have hzK : z ∈ K := by
            rcases eq_swap_or_eq hz' with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · subst h2
              assumption
            · subst h1
              assumption
          exact not_adj_of_noTouch hsub hTouch s hsS hsj (hadj w hwK s hsK hws) z hz
            (hadj s hsK z hzK (hsz z hzend.2))
      exact ih K ⟨fun a ha b hb hab => lpPeeled_adj.mpr ⟨hadj a ha b hb hab, hkeep a ha b hb hab⟩, hK.card_eq⟩

/-! ## The common-neighbour graph -/

/-- The common-neighbour graph of the hubs `S`: a graph on `V` in which two distinct hubs are
adjacent when some vertex is adjacent to both (a hub or not); the vertices outside `S` are isolated. -/
def cmnGraphOn (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj a b := a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ ∃ x, G.Adj a x ∧ G.Adj b x
  symm := ⟨fun a b h => by
    obtain ⟨ha, hb, hne, x, h1, h2⟩ := h
    exact ⟨hb, ha, hne.symm, x, h2, h1⟩⟩
  loopless := ⟨fun a h => h.2.2.1 rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem cmnGraphOn_adj {G : SimpleGraph V} {S : Finset V} {a b : V} (ha : a ∈ S) (hb : b ∈ S)
    (hne : a ≠ b) (x : V) (h1 : G.Adj a x) (h2 : G.Adj b x) : (cmnGraphOn G S).Adj a b :=
  ⟨ha, hb, hne, x, h1, h2⟩

omit [Fintype V] [DecidableEq V] in
theorem cmnGraphOn_adj_mem' {G : SimpleGraph V} {S : Finset V} {a b : V}
    (h : (cmnGraphOn G S).Adj a b) : a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ ∃ x, G.Adj a x ∧ G.Adj b x := h

omit [Fintype V] [DecidableEq V] in
/-- Fewer edges, fewer pairs with a common neighbour. -/
theorem cmnGraphOn_mono_graph {G G' : SimpleGraph V} (hG : G ≤ G') (S : Finset V) :
    cmnGraphOn G S ≤ cmnGraphOn G' S := by
  intro a b h
  obtain ⟨ha, hb, hne, x, h1, h2⟩ := cmnGraphOn_adj_mem' h
  exact ⟨ha, hb, hne, x, hG h1, hG h2⟩

omit [Fintype V] [DecidableEq V] in
/-- Fewer hubs, fewer pairs. -/
theorem cmnGraphOn_mono_set {G : SimpleGraph V} {S₁ S₂ : Finset V} (hS : S₁ ⊆ S₂) :
    cmnGraphOn G S₁ ≤ cmnGraphOn G S₂ := by
  intro a b h
  obtain ⟨ha, hb, hne, x, h1, h2⟩ := cmnGraphOn_adj_mem' h
  exact ⟨hS ha, hS hb, hne, x, h1, h2⟩

omit [Fintype V] [DecidableEq V] in
/-- The common-neighbour graph has no edge with an end outside the hub set. -/
theorem cmnGraphOn_adj_mem {G : SimpleGraph V} {S : Finset V} {a b : V}
    (h : (cmnGraphOn G S).Adj a b) : a ∈ S ∧ b ∈ S :=
  ⟨(cmnGraphOn_adj_mem' h).1, (cmnGraphOn_adj_mem' h).2.1⟩

/-- **A hub set whose common-neighbour graph has no cycle admits an elimination order with hub edges
free.**  A graph without cycles has a hub with at most one neighbour among the hubs
(`SimpleGraph.IsAcyclic.exists_adj_subsingleton`); that hub, or any other one, is the partner.  A hub
`s` other than the partner shares no neighbour with `w`, so the condition of the step holds; and the
common-neighbour graph of the hubs left, in the peeled graph, is a subgraph of the former one. -/
theorem hubPeel2_of_isAcyclic_cmn {G : SimpleGraph V} {S : Finset V} (hS : 2 ≤ S.card)
    (hmeets : ∀ t, IsTriangle G t → ∃ s ∈ S, s ∈ t) (hacy : (cmnGraphOn G S).IsAcyclic) :
    HubPeel2 G S := by
  classical
  have key : ∀ n : ℕ, ∀ (G : SimpleGraph V) (S' : Finset V), S'.card = n → 2 ≤ n → S' ⊆ S →
      (∀ t, IsTriangle G t → ∃ s ∈ S', s ∈ t) → (cmnGraphOn G S').IsAcyclic → HubPeel2 G S' := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro G S' hcard h2 hsub hmeet hacy
        by_cases h2' : S'.card = 2
        · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2'
          refine HubPeel2.base G hab (fun t ht => ?_)
          obtain ⟨s, hs, hst⟩ := hmeet t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl
          · exact Or.inl hst
          · exact Or.inr hst
        · have h3 : 3 ≤ S'.card := by omega
          obtain ⟨w, hw, hleaf⟩ :=
            SimpleGraph.IsAcyclic.exists_adj_subsingleton hacy (S := S') (Finset.card_pos.mp (by omega))
              (fun a b hab => cmnGraphOn_adj_mem hab) (finite_edgeSet_of_fintype _)
          -- the partner of `w`
          obtain ⟨j, hj, hjw, hpartner⟩ : ∃ j ∈ S'.erase w, j ≠ w ∧
              ∀ s ∈ S', (cmnGraphOn G S').Adj w s → s = j := by
            by_cases hex : ∃ s : V, s ∈ S' ∧ (cmnGraphOn G S').Adj w s
            · obtain ⟨s, hs, hadj⟩ := hex
              have hsw : s ≠ w := ((cmnGraphOn G S').ne_of_adj hadj).symm
              refine ⟨s, Finset.mem_erase.mpr ⟨hsw, hs⟩, hsw, fun t ht hadjt => ?_⟩
              have htw : t ≠ w := ((cmnGraphOn G S').ne_of_adj hadjt).symm
              rcases hleaf s t hadj hadjt with hc | hc | hc
              · exact hc.symm
              · exact absurd hc hsw
              · exact absurd hc htw
            · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S'.card)
              have hex' : ∃ j ∈ S', j ≠ w := by
                by_cases hc : a = w
                · exact ⟨b, hb, fun hc' => hab (hc.trans hc'.symm)⟩
                · exact ⟨a, ha, hc⟩
              obtain ⟨j, hj, hjw⟩ := hex'
              exact ⟨j, Finset.mem_erase.mpr ⟨hjw, hj⟩, hjw, fun t ht hadjt => absurd ⟨t, ht, hadjt⟩ hex⟩
          have hwE : w ∉ S'.erase w := Finset.notMem_erase w S'
          have hjE : j ∈ S'.erase w := hj
          have hsubS' : S'.erase w ⊆ S' := Finset.erase_subset _ _
          obtain ⟨N, hN, hsubN, hmax⟩ := lam_spec G w (insert w (S'.erase w))
          have hm : ∀ t, IsTriangle G t → w ∈ t ∨ ∃ s ∈ S'.erase w, s ∈ t := by
            intro t ht
            obtain ⟨s, hs, hst⟩ := hmeet t ht
            by_cases hw' : s = w
            · exact Or.inl (by rw [← hw']; exact hst)
            · exact Or.inr ⟨s, Finset.mem_erase.mpr ⟨hw', hs⟩, hst⟩
          rw [← Finset.insert_erase hw]
          refine HubPeel2.step G w j (S'.erase w) hwE hjE hm ?_ ?_ N hN hsubN hmax ?_
          · intro s hs hsj x y _ hwx _ _ _
            have hws : w ≠ s := fun hc => (Finset.mem_erase.mp hs).1 hc.symm
            intro h
            obtain ⟨hsx, _⟩ := h
            exact absurd (hpartner s (hsubS' hs) (cmnGraphOn_adj hw (hsubS' hs) hws x hwx hsx)) hsj
          · intro s hs hsj _ x y _ hwx hwy _ _
            have hws : w ≠ s := fun hc => (Finset.mem_erase.mp hs).1 hc.symm
            intro h
            rcases h with h | h
            · exact absurd (hpartner s (hsubS' hs) (cmnGraphOn_adj hw (hsubS' hs) hws x hwx h)) hsj
            · exact absurd (hpartner s (hsubS' hs) (cmnGraphOn_adj hw (hsubS' hs) hws y hwy h)) hsj
          · have hcard' : (S'.erase w).card = n - 1 := by
              rw [Finset.card_erase_of_mem hw, hcard]
            exact ih (n - 1) (by omega) (lpPeeled G w N) (S'.erase w) hcard' (by omega)
              (hsubS'.trans hsub) (fun t ht => lpPeeled_meets hN hsubN hmax hm ht)
              (SimpleGraph.IsAcyclic.anti
                (le_trans (cmnGraphOn_mono_graph (lpPeeled_le G w N) (S'.erase w)) (cmnGraphOn_mono_set hsubS'))
                hacy)
  exact key S.card G S rfl hS (subset_refl _) hmeets hacy

/-! ## Any number of hubs: the theorems -/

/-- **Common-Neighbour Forest Theorem.**  If at least two hubs meet every triangle of `G` and their
common-neighbour graph has no cycle, then `tau G ≤ 2 * nu G`. -/
theorem cmn_forest_hub_thm {G : SimpleGraph V} {S : Finset V} (hS : 2 ≤ S.card)
    (hmeets : ∀ t, IsTriangle G t → ∃ s ∈ S, s ∈ t) (hacy : (cmnGraphOn G S).IsAcyclic) :
    tau G ≤ 2 * nu G :=
  hub_peel2_thm (hubPeel2_of_isAcyclic_cmn hS hmeets hacy)

/-- **The upstream shape.**  The statement of `Erdos167.erdos_167` holds for every graph with a hub
set whose common-neighbour graph has no cycle. -/
theorem cmn_forest_hub_erdos_167_thm {G : SimpleGraph V} {S : Finset V} (hS : 2 ≤ S.card)
    (hmeets : ∀ t, IsTriangle G t → ∃ s ∈ S, s ∈ t) (hacy : (cmnGraphOn G S).IsAcyclic) (k : ℕ)
    (hk : ∀ T, G.IsTrianglePacking T → T.card ≤ k) : G.CanBeMadeTriangleFree (2 * k) :=
  hub_peel2_erdos_167_thm (hubPeel2_of_isAcyclic_cmn hS hmeets hacy) k hk

/-- **No common neighbours.**  If at least two hubs meet every triangle of `G` and no two of them have
a common neighbour (a hub counts: `x` ranges over all vertices), then `tau G ≤ 2 * nu G`.  A special
case of `cmn_forest_hub_thm`, and of the Forest Theorem of `HubForest.lean`: no hub is adjacent to two
others, so the hub graph has maximum degree at most 1. -/
theorem no_cmn_hub_thm {G : SimpleGraph V} {S : Finset V} (hS : 2 ≤ S.card)
    (hmeets : ∀ t, IsTriangle G t → ∃ s ∈ S, s ∈ t)
    (hno : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ x, ¬ (G.Adj a x ∧ G.Adj b x)) : tau G ≤ 2 * nu G :=
  cmn_forest_hub_thm hS hmeets
    (SimpleGraph.IsAcyclic.anti (fun a b hab => by
      obtain ⟨ha, hb, hne, x, h1, h2⟩ := cmnGraphOn_adj_mem' hab
      exact absurd ⟨h1, h2⟩ (hno a ha b hb hne x)) isAcyclic_bot)

/-- **The upstream shape.**  The statement of `Erdos167.erdos_167` holds for every graph with a hub
set of at least two vertices, no two of which have a common neighbour, meeting every triangle. -/
theorem no_cmn_hub_erdos_167_thm {G : SimpleGraph V} {S : Finset V} (hS : 2 ≤ S.card)
    (hmeets : ∀ t, IsTriangle G t → ∃ s ∈ S, s ∈ t)
    (hno : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ x, ¬ (G.Adj a x ∧ G.Adj b x)) (k : ℕ)
    (hk : ∀ T, G.IsTrianglePacking T → T.card ≤ k) : G.CanBeMadeTriangleFree (2 * k) :=
  hub_peel2_erdos_167_thm
    (hubPeel2_of_isAcyclic_cmn hS hmeets
      (SimpleGraph.IsAcyclic.anti (fun a b hab => by
        obtain ⟨ha, hb, hne, x, h1, h2⟩ := cmnGraphOn_adj_mem' hab
        exact absurd ⟨h1, h2⟩ (hno a ha b hb hne x)) isAcyclic_bot)) k hk

/-! ## Three hubs -/

/-- Three hubs `w`, `j`, `r`: every triangle of `G` contains one of them; the three are distinct; and
no vertex outside the triple is adjacent to both `w` and `r`. -/
structure HubTriPeel (G : SimpleGraph V) (w j r : V) : Prop where
  w_ne_j : w ≠ j
  w_ne_r : w ≠ r
  j_ne_r : j ≠ r
  meets : ∀ t, IsTriangle G t → w ∈ t ∨ j ∈ t ∨ r ∈ t
  no_cmn : ∀ ⦃z : V⦄, z ≠ w → z ≠ j → z ≠ r → ¬ (G.Adj w z ∧ G.Adj r z)

/-- A triple `w`, `j`, `r` as above gives an elimination order with hub edges free: `w` is peeled with
partner `j`, and `j`, `r` are left.  The hub left other than the partner is `r`, which shares no
neighbour with `w` outside the triple, so neither hypothesis of the step can fail. -/
theorem hubPeel2_of_hubTriPeel {G : SimpleGraph V} {w j r : V} (h : HubTriPeel G w j r) :
    HubPeel2 G {w, j, r} := by
  obtain ⟨N, hN, hsub, hmax⟩ := lam_spec G w {w, j, r}
  have hw : w ∉ ({j, r} : Finset V) := by simp [h.w_ne_j, h.w_ne_r]
  have hjr : j ∈ ({j, r} : Finset V) := by simp
  have hrr : r ∈ ({j, r} : Finset V) := by simp
  have hm : ∀ t, IsTriangle G t → w ∈ t ∨ ∃ s ∈ ({j, r} : Finset V), s ∈ t := by
    intro t ht
    rcases h.meets t ht with hw' | hj | hr
    · exact Or.inl hw'
    · exact Or.inr ⟨j, hjr, hj⟩
    · exact Or.inr ⟨r, hrr, hr⟩
  have hrs : ∀ s ∈ ({j, r} : Finset V), s ≠ j → r = s := by
    intro s hs hsj
    rcases Finset.mem_insert.mp hs with hc | hc
    · exact absurd hc hsj
    · exact (Finset.mem_singleton.mp hc).symm
  refine HubPeel2.step G w j {j, r} hw hjr hm ?_ ?_ N hN hsub hmax ?_
  · intro s hs hsj x y _ hwx _ hx _
    have hrs' := hrs s hs hsj
    subst hrs'
    have hxw : x ≠ w := fun hc => hx (by rw [hc]; simp)
    have hxj : x ≠ j := fun hc => hx (by rw [hc]; simp)
    have hxr : x ≠ r := fun hc => hx (by rw [hc]; simp)
    intro hp
    exact (h.no_cmn hxw hxj hxr ⟨hwx, hp.1⟩).elim
  · intro s hs hsj _ x y _ hwx hwy hx hy
    have hrs' := hrs s hs hsj
    subst hrs'
    have hxw : x ≠ w := fun hc => hx (by rw [hc]; simp)
    have hxj : x ≠ j := fun hc => hx (by rw [hc]; simp)
    have hxr : x ≠ r := fun hc => hx (by rw [hc]; simp)
    have hyw : y ≠ w := fun hc => hy (by rw [hc]; simp)
    have hyj : y ≠ j := fun hc => hy (by rw [hc]; simp)
    have hyr : y ≠ r := fun hc => hy (by rw [hc]; simp)
    intro hp
    rcases hp with hp | hp
    · exact (h.no_cmn hxw hxj hxr ⟨hwx, hp⟩).elim
    · exact (h.no_cmn hyw hyj hyr ⟨hwy, hp⟩).elim
  · refine HubPeel2.base _ h.j_ne_r (fun t ht => ?_)
    obtain ⟨s, hs, hst⟩ := lpPeeled_meets hN hsub hmax hm ht
    rcases Finset.mem_insert.mp hs with hc | hc
    · exact Or.inl (by rw [← hc]; exact hst)
    · exact Or.inr (by rw [← Finset.mem_singleton.mp hc]; exact hst)

/-- **Hub-Triangle-Peel Theorem.**  If `w`, `j`, `r` meet every triangle of `G` and no vertex outside
the triple is adjacent to both `w` and `r`, then `tau G ≤ 2 * nu G`. -/
theorem hub_tri_peel_thm {G : SimpleGraph V} {w j r : V} (h : HubTriPeel G w j r) : tau G ≤ 2 * nu G :=
  hub_peel2_thm (hubPeel2_of_hubTriPeel h)

/-- **The upstream shape.**  The statement of `Erdos167.erdos_167` holds for every graph with three
vertices as in `hub_tri_peel_thm`. -/
theorem hub_tri_peel_erdos_167_thm {G : SimpleGraph V} {w j r : V} (h : HubTriPeel G w j r) (k : ℕ)
    (hk : ∀ T, G.IsTrianglePacking T → T.card ≤ k) : G.CanBeMadeTriangleFree (2 * k) :=
  hub_peel2_erdos_167_thm (hubPeel2_of_hubTriPeel h) k hk

/-- **Every graph with three vertices as in `hub_tri_peel_thm` is `K₅`-free.** -/
theorem K5_free_of_hub_tri_peel_thm {G : SimpleGraph V} {w j r : V} (h : HubTriPeel G w j r) :
    G.CliqueFree 5 :=
  K5_free_of_hub_peel2_thm (hubPeel2_of_hubTriPeel h)

end Book167

end
