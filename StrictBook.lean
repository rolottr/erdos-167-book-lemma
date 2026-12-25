module

public import TwoHub
public import Sharp

/-!
# The Strict Book Lemma

For every triangle-free graph `C` with an edge, `tau (book C) ≤ 2 * nu (book C)`, with equality only for
`C = K₂` (the book is then `K₄`).  So for every core with an edge other than `K₂`,

`tau (book C) ≤ 2 * nu (book C) - 1`,

and `tau (book C) = 2 * nu (book C)` holds exactly when `C` has two vertices.

Let `M` be a maximum 2-matching of `C` without odd cycles (`beta C = |M|`).

* If a vertex `z` of `C` lies on no edge of `M`, the triangles `uxy`, `vxy` for `xy` in the two colour
  classes of `M` and the triangle `uvz` are pairwise edge-disjoint, so any packing bound `k` satisfies
  `|M| + 1 ≤ k` (and `nu (book C) ≥ |M| + 1`), while the Book Lemma chain gives a cover of size at most
  `1 + f C ≤ 2 * |M| ≤ 2 * k - 2 ≤ 2 * k - 1`.
* Otherwise every vertex of `C` lies on `M`.  Then a triangle cover of `book C` of size at most
  `2 * |M| - 1` (hence at most `2 * k - 1` for any packing bound `k ≥ |M|`) is built directly from the
  degrees in `M`, with `V₁`, `V₂` the vertices of `M`-degree one and two.
  * `|V₁| = 0`: all `u`-spokes (`Su = V`), all `v`-spokes except at the ends `x`, `y` of one edge of
    `M` (`Sv = V ∖ {x, y}`), and the core edge `xy`, omitting the hub edge (`E0 = ∅`, since the
    `u`-spokes at every core vertex already meet every triangle containing both hubs; size `2 * |M| - 1`).
  * `|V₁| ≥ 4`: the hub edge, both spokes at every vertex of `V₂`, and the edges inside `V₁`, which form
    a matching (the argument of the Book Inequality).
  * `|V₁| = 2`, say `V₁ = {a, b}` (`cover_two_endpoints`).  If `ab` is not an edge of `C`, the hub
    edge and both spokes at `V₂` (`cover_a`).  If `ab` is an edge and `a` lies on an edge `ap` of
    `M` with `p ∉ {a, b}`, take the hub edge, both spokes at `V₂ ∖ {p}`, and the edges `ab`, `ap`
    (`bp` is not an edge: `C` is triangle-free; `cover_b`).  If the edge of `M` at `a` is `ab`
    itself: if `a` has a neighbour `w` of `M`-degree two, swap the edge of `M` at `w` for `aw`; this
    gives a maximum 2-matching `M'` whose vertices of `M'`-degree one are `w₁` (the other end of the
    swapped edge) and `b`, and the cover is that of `cover_a` or of `cover_b` according to whether
    `w₁` and `b` are adjacent in `C` (`even2_swap'`, `swap_case`); if only `b` has such a neighbour,
    swap at it for `bw` instead, with the roles of `a` and `b` exchanged.  If neither `a` nor `b` has
    a neighbour of `M`-degree two, they are adjacent only to each other: a third vertex of `C` lies
    on an edge of `M` that is not `ab`, so `C` without the edge `ab` has an edge, the Book Inequality
    applies to it, and its largest 2-matching without odd cycles has at most `|M| - 1` edges, since
    no edge of it meets `a` or `b`, so that `ab` can be added to any such 2-matching; the cover
    consists of the hub edge, both spokes at the vertices of a minimum 2-cover of `C - ab`, and its
    edges together with `ab`, at most `2 * |M| - 1` edges in all.
-/

@[expose] public section

namespace Book167

open Classical SimpleGraph Relation Sum

universe u v

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## A general family of book covers -/

/-- A cover of the book by the `u`-spokes at `Su`, the `v`-spokes at `Sv`, the lifted core edges `F`,
and optional extra edges `E0` (empty or containing the hub edge). -/
noncomputable def genCover (Su Sv : Finset V) (F : Finset (Sym2 V))
    (E0 : Finset (Sym2 (V ⊕ Bool))) : Finset (Sym2 (V ⊕ Bool)) :=
  Su.image (spoke false) ∪ Sv.image (spoke true) ∪ F.image coreEdge ∪ E0

theorem genCover_mem (C : SimpleGraph V) {Su Sv : Finset V} {F : Finset (Sym2 V)}
    {E0 : Finset (Sym2 (V ⊕ Bool))} (hF : F ⊆ C.edgeFinset) (hE0 : E0 ⊆ (book C).edgeFinset) :
    genCover Su Sv F E0 ⊆ (book C).edgeFinset := by
  intro e he
  rcases Finset.mem_union.mp he with he | he
  · rcases Finset.mem_union.mp he with he | he
    · rcases Finset.mem_union.mp he with he | he
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
        exact spoke_mem C false x
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
        exact spoke_mem C true x
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp he
      exact (coreEdge_mem C).mpr (hF hg)
  · exact hE0 he

omit [Fintype V] in
theorem mem_genCover_spoke_u {Su Sv : Finset V} {F : Finset (Sym2 V)}
    {E0 : Finset (Sym2 (V ⊕ Bool))} {a : V} (haS : a ∈ Su) : spoke false a ∈ genCover Su Sv F E0 := by
  simp only [genCover, Finset.mem_union, Finset.mem_image]
  exact Or.inl (Or.inl (Or.inl ⟨a, haS, rfl⟩))

omit [Fintype V] in
theorem mem_genCover_spoke_v {Su Sv : Finset V} {F : Finset (Sym2 V)}
    {E0 : Finset (Sym2 (V ⊕ Bool))} {a : V} (haS : a ∈ Sv) : spoke true a ∈ genCover Su Sv F E0 := by
  simp only [genCover, Finset.mem_union, Finset.mem_image]
  exact Or.inl (Or.inl (Or.inr ⟨a, haS, rfl⟩))

omit [Fintype V] in
theorem mem_genCover_core {Su Sv : Finset V} {F : Finset (Sym2 V)}
    {E0 : Finset (Sym2 (V ⊕ Bool))} {e : Sym2 V} (he : e ∈ F) : coreEdge e ∈ genCover Su Sv F E0 := by
  simp only [genCover, Finset.mem_union, Finset.mem_image]
  exact Or.inl (Or.inr ⟨e, he, rfl⟩)

omit [Fintype V] in
theorem mem_genCover_extra {Su Sv : Finset V} {F : Finset (Sym2 V)}
    {E0 : Finset (Sym2 (V ⊕ Bool))} {e : Sym2 (V ⊕ Bool)} (he : e ∈ E0) : e ∈ genCover Su Sv F E0 := by
  simp only [genCover, Finset.mem_union]
  exact Or.inr he

omit [Fintype V] [DecidableEq V] in
theorem edgeIn_spoke_core (i : Bool) (z : V) (p : Finset (V ⊕ Bool)) (hp0 : inr i ∈ p)
    (hp1 : inl z ∈ p) : EdgeIn (spoke i z) p := by
  intro w hw
  rw [spoke] at hw
  rcases Sym2.mem_iff.mp hw with rfl | rfl
  · exact hp0
  · exact hp1

omit [Fintype V] [DecidableEq V] in
theorem edgeIn_core (x y : V) (p : Finset (V ⊕ Bool)) (hx : inl x ∈ p) (hy : inl y ∈ p) :
    EdgeIn (coreEdge s(x, y)) p := by
  intro w hw
  rw [mem_coreEdge] at hw
  obtain ⟨z, hz, hzw⟩ := hw
  rcases Sym2.mem_iff.mp hz with rfl | rfl
  · exact hzw ▸ hx
  · exact hzw ▸ hy

/-- Every triangle of the book over a triangle-free core is met by a cover of the family, provided
every core edge has an endpoint carrying a `u`-spoke or lies in `F`, the same with `v`, and every
vertex carries a spoke or the hub edge is present. -/
theorem genCover_meets (C : SimpleGraph V) (hC : C.CliqueFree 3) {Su Sv : Finset V}
    {F : Finset (Sym2 V)} {E0 : Finset (Sym2 (V ⊕ Bool))}
    (hu : ∀ e ∈ C.edgeFinset, (∃ a ∈ e, a ∈ Su) ∨ e ∈ F)
    (hv : ∀ e ∈ C.edgeFinset, (∃ a ∈ e, a ∈ Sv) ∨ e ∈ F)
    (hT : ∀ z : V, z ∈ Su ∨ z ∈ Sv ∨ hubEdge ∈ E0) {t : Finset (V ⊕ Bool)}
    (ht : IsTriangle (book C) t) : ∃ e ∈ genCover Su Sv F E0, EdgeIn e t := by
  obtain ⟨hcard, hadj⟩ := ht
  -- a triangle with exactly one hub `inr i`
  have key : ∀ i : Bool, (inr i) ∈ t → (inr (!i)) ∉ t → ∃ e ∈ genCover Su Sv F E0, EdgeIn e t := by
    intro i hi hi'
    obtain ⟨x, y, hxy, hrest⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hi]; omega)
    have hxer : x ∈ t.erase (inr i) := by rw [hrest]; exact Finset.mem_insert_self x {y}
    have hyer : y ∈ t.erase (inr i) := by rw [hrest]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    have hxt : x ∈ t := Finset.mem_of_mem_erase hxer
    have hyt : y ∈ t := Finset.mem_of_mem_erase hyer
    have hxni : x ≠ inr i := (Finset.mem_erase.mp hxer).1
    have hyni : y ≠ inr i := (Finset.mem_erase.mp hyer).1
    have hxj : x ≠ inr (!i) := fun h => hi' (h ▸ hxt)
    have hyj : y ≠ inr (!i) := fun h => hi' (h ▸ hyt)
    obtain ⟨x₀, rfl⟩ := exists_core_of_not_hub
      (by cases i with
        | false => exact hxni
        | true => exact hxj)
      (by cases i with
        | false => exact hxj
        | true => exact hxni)
    obtain ⟨y₀, rfl⟩ := exists_core_of_not_hub
      (by cases i with
        | false => exact hyni
        | true => exact hyj)
      (by cases i with
        | false => exact hyj
        | true => exact hyni)
    have hadjxy : C.Adj x₀ y₀ := (book_adj_core C).mp (hadj _ hxt _ hyt hxy)
    have hmem : s(x₀, y₀) ∈ C.edgeFinset :=
      SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet _).mpr hadjxy)
    cases i with
    | false =>
        rcases hu s(x₀, y₀) hmem with ⟨a, ha, haS⟩ | hvF
        · have hvt : inl a ∈ t := by
            rcases Sym2.mem_iff.mp ha with rfl | rfl
            · exact hxt
            · exact hyt
          exact ⟨spoke false a, mem_genCover_spoke_u haS, edgeIn_spoke_core false a t hi hvt⟩
        · exact ⟨coreEdge s(x₀, y₀), mem_genCover_core hvF, edgeIn_core x₀ y₀ t hxt hyt⟩
    | true =>
        rcases hv s(x₀, y₀) hmem with ⟨a, ha, haS⟩ | hvF
        · have hvt : inl a ∈ t := by
            rcases Sym2.mem_iff.mp ha with rfl | rfl
            · exact hxt
            · exact hyt
          exact ⟨spoke true a, mem_genCover_spoke_v haS, edgeIn_spoke_core true a t hi hvt⟩
        · exact ⟨coreEdge s(x₀, y₀), mem_genCover_core hvF, edgeIn_core x₀ y₀ t hxt hyt⟩
  by_cases hboth : inr false ∈ t ∧ inr true ∈ t
  · -- the hub triangle: a spoke of its third vertex, or the hub edge
    have hm0 : inr false ∈ t.erase (inr true) := Finset.mem_erase.mpr ⟨by simp, hboth.1⟩
    have hcard1 : ((t.erase (inr true)).erase (inr false)).card = 1 := by
      rw [Finset.card_erase_of_mem hm0, Finset.card_erase_of_mem hboth.2, hcard]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
    have hwe : w ∈ (t.erase (inr true)).erase (inr false) := by
      rw [hw]; exact Finset.mem_singleton_self w
    have hwt : w ∈ t := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hwe)
    have hw0 : w ≠ inr false := (Finset.mem_erase.mp hwe).1
    have hw1 : w ≠ inr true := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hwe)).1
    obtain ⟨z, rfl⟩ := exists_core_of_not_hub hw0 hw1
    rcases hT z with h | h | h
    · exact ⟨spoke false z, mem_genCover_spoke_u h, edgeIn_spoke_core false z t hboth.1 hwt⟩
    · exact ⟨spoke true z, mem_genCover_spoke_v h, edgeIn_spoke_core true z t hboth.2 hwt⟩
    · exact ⟨hubEdge, mem_genCover_extra h, by
        intro w' hw'
        rw [hubEdge] at hw'
        rcases Sym2.mem_iff.mp hw' with rfl | rfl
        · exact hboth.1
        · exact hboth.2⟩
  by_cases h0 : inr false ∈ t
  · have h1 : inr (!false) ∉ t := fun hh => hboth ⟨h0, hh⟩
    exact key false h0 h1
  by_cases h1 : inr true ∈ t
  · have h0' : inr (!true) ∉ t := fun hh => hboth ⟨hh, h1⟩
    exact key true h1 h0'
  -- no hub: three core vertices forming a triangle in `C`
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard
  have hmemx : x ∈ ({x, y, z} : Finset (V ⊕ Bool)) := Finset.mem_insert_self _ _
  have hmemy : y ∈ ({x, y, z} : Finset (V ⊕ Bool)) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hmemz : z ∈ ({x, y, z} : Finset (V ⊕ Bool)) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨x₀, rfl⟩ := exists_core_of_not_hub (fun h => h0 (h ▸ hmemx)) (fun h => h1 (h ▸ hmemx))
  obtain ⟨y₀, rfl⟩ := exists_core_of_not_hub (fun h => h0 (h ▸ hmemy)) (fun h => h1 (h ▸ hmemy))
  obtain ⟨z₀, rfl⟩ := exists_core_of_not_hub (fun h => h0 (h ▸ hmemz)) (fun h => h1 (h ▸ hmemz))
  have hA1 : C.Adj x₀ y₀ := (book_adj_core C).mp (hadj _ hmemx _ hmemy hxy)
  have hA2 : C.Adj x₀ z₀ := (book_adj_core C).mp (hadj _ hmemx _ hmemz hxz)
  have hA3 : C.Adj y₀ z₀ := (book_adj_core C).mp (hadj _ hmemy _ hmemz hyz)
  exact (hC {x₀, y₀, z₀} (SimpleGraph.is3Clique_iff.mpr ⟨x₀, y₀, z₀, hA1, hA2, hA3, rfl⟩)).elim

omit [Fintype V] in
/-- The size of a cover of the family. -/
theorem genCover_card (Su Sv : Finset V) (F : Finset (Sym2 V)) (E0 : Finset (Sym2 (V ⊕ Bool))) :
    (genCover Su Sv F E0).card ≤ Su.card + Sv.card + F.card + E0.card := by
  unfold genCover
  have h1 := Finset.card_union_le (Su.image (spoke false) ∪ Sv.image (spoke true) ∪ F.image coreEdge) E0
  have h2 := Finset.card_union_le (Su.image (spoke false) ∪ Sv.image (spoke true)) (F.image coreEdge)
  have h3 := Finset.card_union_le (Su.image (spoke false)) (Sv.image (spoke true))
  have h4 := Finset.card_image_le (s := Su) (f := spoke false)
  have h5 := Finset.card_image_le (s := Sv) (f := spoke true)
  have h6 := Finset.card_image_le (s := F) (f := coreEdge)
  omega

/-- A cover of the family is a triangle cover of the book. -/
theorem genCover_isTriangleCover (C : SimpleGraph V) (hC : C.CliqueFree 3) {Su Sv : Finset V}
    {F : Finset (Sym2 V)} {E0 : Finset (Sym2 (V ⊕ Bool))} (hF : F ⊆ C.edgeFinset)
    (hE0 : E0 ⊆ (book C).edgeFinset)
    (hu : ∀ e ∈ C.edgeFinset, (∃ a ∈ e, a ∈ Su) ∨ e ∈ F)
    (hv : ∀ e ∈ C.edgeFinset, (∃ a ∈ e, a ∈ Sv) ∨ e ∈ F)
    (hT : ∀ z : V, z ∈ Su ∨ z ∈ Sv ∨ hubEdge ∈ E0) :
    IsTriangleCover (book C) (genCover Su Sv F E0) :=
  ⟨genCover_mem C hF hE0, fun _t ht => genCover_meets C hC hu hv hT ht⟩

/-! ## The free hub triangle -/

omit [Fintype V] in
/-- Inserting a triangle that meets every member of a packing in at most one vertex. -/
theorem isTrianglePacking_insert {G : SimpleGraph V} {P : Finset (Finset V)} {t : Finset V}
    (hP : G.IsTrianglePacking P) (ht : G.IsNClique 3 t) (hnt : t ∉ P)
    (hinter : ∀ s ∈ P, (s ∩ t).card ≤ 1) : G.IsTrianglePacking (insert t P) := by
  refine ⟨?_, ?_⟩
  · intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ht
    · exact hP.1 s hs
  · intro s hs t' ht' hne
    have hs' : s ∈ insert t P := Finset.mem_coe.mp hs
    have ht'' : t' ∈ insert t P := Finset.mem_coe.mp ht'
    rcases Finset.mem_insert.mp hs' with rfl | hsP <;> rcases Finset.mem_insert.mp ht'' with rfl | htP
    · exact absurd rfl hne
    · rw [Finset.inter_comm]
      exact hinter t' htP
    · exact hinter s hsP
    · exact hP.2 (Finset.mem_coe.mpr hsP) (Finset.mem_coe.mpr htP) hne

/-- The triangle of both hubs and the core vertex `z`. -/
noncomputable def hubTriT (z : V) : Finset (V ⊕ Bool) := {inr false, inr true, inl z}

omit [Fintype V] in
theorem isNClique_hubTriT (C : SimpleGraph V) (z : V) : (book C).IsNClique 3 (hubTriT z) := by
  have h1 : (book C).Adj (inr false) (inr true) := by simp [book, bookAdj]
  have h2 : (book C).Adj (inr false) (inl z) := by simp [book, bookAdj]
  have h3 : (book C).Adj (inr true) (inl z) := by simp [book, bookAdj]
  exact isNClique_triple h1 h2 h3 (by simp) (by simp) (by simp)

omit [Fintype V] in
theorem hubTriT_not_mem (z : V) {red blue : Finset (Sym2 V)} :
    hubTriT z ∉ bookPacking red blue := by
  intro hmem
  rcases Finset.mem_union.mp hmem with h | h
  · obtain ⟨e, -, hEq⟩ := Finset.mem_image.mp h
    have ht : inr true ∈ hubTri false e := by
      rw [hEq]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    rw [mem_hubTri] at ht
    rcases ht with h' | ⟨_, _, h'⟩
    · exact absurd (Sum.inr.inj h') (by decide)
    · exact absurd h' (by simp)
  · obtain ⟨e, -, hEq⟩ := Finset.mem_image.mp h
    have ht : inr false ∈ hubTri true e := by
      rw [hEq]
      exact Finset.mem_insert_self _ _
    rw [mem_hubTri] at ht
    rcases ht with h' | ⟨_, _, h'⟩
    · exact absurd (Sum.inr.inj h') (by decide)
    · exact absurd h' (by simp)

/-- The packing of the book built from a 2-matching without odd cycles, its size, and the fact that
each of its edges lies in the 2-matching. -/
theorem bookPacking_spec (C : SimpleGraph V) {M : Finset (Sym2 V)} (hM : Even2Matching C M) :
    ∃ red blue : Finset (Sym2 V), (book C).IsTrianglePacking (bookPacking red blue) ∧
      M.card = red.card + blue.card ∧ ∀ e ∈ red ∪ blue, e ∈ M := by
  obtain ⟨h2, red, blue, hred, hblue, hdisj, hunion⟩ := hM
  have hsub : red ⊆ C.edgeFinset := fun e he =>
    h2.subset (by rw [← hunion]; exact Finset.mem_union_left _ he)
  have hsub' : blue ⊆ C.edgeFinset := fun e he =>
    h2.subset (by rw [← hunion]; exact Finset.mem_union_right _ he)
  exact ⟨red, blue, isTrianglePacking_bookPacking C hred hblue hdisj hsub hsub',
    by rw [← hunion, Finset.card_union_of_disjoint hdisj], fun _e he => by
      rw [← hunion]; exact he⟩

omit [Fintype V] in
/-- A triangle of the book packing meets the hub triangle over `z` in its hub only, provided the edge
of the triangle avoids `z`. -/
theorem inter_hubTriT_le_one {i : Bool} {e : Sym2 V} {z : V} (hz : z ∉ e) :
    (hubTri i e ∩ hubTriT z).card ≤ 1 := by
  have hsub : hubTri i e ∩ hubTriT z ⊆ ({inr i} : Finset (V ⊕ Bool)) := by
    intro x hx
    obtain ⟨hx, hx'⟩ := Finset.mem_inter.mp hx
    simp only [hubTriT, Finset.mem_insert, Finset.mem_singleton] at hx'
    rw [mem_hubTri] at hx
    rcases hx with rfl | ⟨x₀, hx₀, rfl⟩
    · exact Finset.mem_singleton_self _
    · rcases hx' with h' | h' | h'
      · exact absurd h' (by simp)
      · exact absurd h' (by simp)
      · exact absurd (Sum.inl.inj h' ▸ hx₀) hz
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)

omit [Fintype V] in
/-- Each triangle of a book packing meets the hub triangle over `z` in at most one vertex, provided
no edge of the packing passes through `z`. -/
theorem packing_inter_hubTriT {red blue : Finset (Sym2 V)} {z : V}
    (hz : ∀ e ∈ red ∪ blue, z ∉ e) : ∀ s ∈ bookPacking red blue, (s ∩ hubTriT z).card ≤ 1 := by
  intro s hs
  rcases Finset.mem_union.mp hs with h | h
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
    exact inter_hubTriT_le_one (hz e (Finset.mem_union_left _ he))
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
    exact inter_hubTriT_le_one (hz e (Finset.mem_union_right _ he))

/-- If the core vertex `z` lies on no edge of the 2-matching, the hub triangle over `z` extends the
packing of the book by one: every bound `k` on the triangle packings of the book exceeds the size
of the 2-matching. -/
theorem card_le_of_uncovered (C : SimpleGraph V) {k : ℕ}
    (hk : ∀ T, (book C).IsTrianglePacking T → T.card ≤ k)
    {M : Finset (Sym2 V)} (hM : Even2Matching C M) {z : V} (hz : z ∉ ends M) :
    M.card + 1 ≤ k := by
  obtain ⟨red, blue, hP, hcard, hsub⟩ := bookPacking_spec C hM
  have hinter := packing_inter_hubTriT (z := z)
    (fun e he hze => hz (mem_of_mem_edge (hsub e he) hze))
  have hP' := isTrianglePacking_insert hP (isNClique_hubTriT C z) (hubTriT_not_mem z) hinter
  have h := hk _ hP'
  rw [Finset.card_insert_of_notMem (hubTriT_not_mem z), bookPacking_card, ← hcard] at h
  exact h

/-- If the core vertex `z` lies on no edge of the 2-matching, the hub triangle over `z` extends the
packing of the book by one. -/
theorem nu_book_ge_of_uncovered (C : SimpleGraph V) {M : Finset (Sym2 V)} (hM : Even2Matching C M)
    {z : V} (hz : z ∉ ends M) : M.card + 1 ≤ nu (book C) :=
  card_le_of_uncovered C (fun _ hT => le_nu hT) hM hz

/-- The packing of the Book Lemma: `nu (book C)` is at least the size of any 2-matching of `C` without
odd cycles. -/
theorem nu_book_ge_beta (C : SimpleGraph V) {M : Finset (Sym2 V)} (hM : Even2Matching C M) :
    M.card ≤ nu (book C) := by
  obtain ⟨red, blue, hP, hcard, -⟩ := bookPacking_spec C hM
  have h := le_nu hP
  rw [bookPacking_card, ← hcard] at h
  exact h

/-! ## Small facts about 2-matchings -/

omit [Fintype V] in
/-- The degree does not grow along subsets of the edge set. -/
theorem deg_le_mono {M M' : Finset (Sym2 V)} (h : M ⊆ M') (v : V) : deg M v ≤ deg M' v :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

omit [Fintype V] in
/-- Erasing an element of the left part of a disjoint union. -/
theorem erase_union_left {A B : Finset (Sym2 V)} {e₀ : Sym2 V} (hd : Disjoint A B) (he₀ : e₀ ∈ A) :
    (A.erase e₀) ∪ B = (A ∪ B).erase e₀ := by
  ext e
  simp only [Finset.mem_union, Finset.mem_erase]
  by_cases he : e = e₀
  · subst he
    constructor
    · rintro (⟨h, -⟩ | h)
      · exact absurd rfl h
      · exact absurd h ((Finset.disjoint_left.mp hd) he₀)
    · rintro ⟨h, -⟩
      exact absurd rfl h
  · tauto

/-- Removing an edge keeps a 2-matching without odd cycles. -/
theorem even2_erase {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : Even2Matching G M)
    {e₀ : Sym2 V} (he₀ : e₀ ∈ M) : Even2Matching G (M.erase e₀) := by
  obtain ⟨h2, red, blue, hred, hblue, hdisj, hunion⟩ := hM
  have h2' : Is2Matching G (M.erase e₀) :=
    ⟨(Finset.erase_subset e₀ M).trans h2.subset, fun v =>
      le_trans (deg_le_mono (Finset.erase_subset e₀ M) v) (h2.deg_le_two v)⟩
  have hmem : e₀ ∈ red ∪ blue := by rw [hunion]; exact he₀
  rcases Finset.mem_union.mp hmem with h0 | h0
  · exact ⟨h2', red.erase e₀, blue, isMatchingEdges_subset (Finset.erase_subset _ _) hred, hblue,
      Finset.disjoint_left.mpr fun e he he' =>
        (Finset.disjoint_left.mp hdisj) ((Finset.erase_subset _ _) he) he',
      by rw [erase_union_left hdisj h0, hunion]⟩
  · exact ⟨h2', red, blue.erase e₀, hred,
      isMatchingEdges_subset (Finset.erase_subset _ _) hblue,
      Finset.disjoint_right.mpr fun e he he' =>
        (Finset.disjoint_right.mp hdisj) ((Finset.erase_subset _ _) he) he',
      by rw [Finset.union_comm, erase_union_left hdisj.symm h0, Finset.union_comm, hunion]⟩

/-- Swapping an edge `e₀` of `M` for an edge `xy` whose end `y` lies on `e₀`, the other end `x` lying on
at most one edge of `M`, and `x`, `y` lying in no common component of `M - e₀`. -/
theorem even2_swap' {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : Even2Matching G M)
    {e₀ : Sym2 V} (he₀ : e₀ ∈ M) {x y : V} (hxy : x ≠ y) (hy : y ∈ e₀) (hx : x ∉ e₀)
    (hx1 : deg M x ≤ 1) (hr : ¬ (edgeGraph (M.erase e₀)).Reachable x y)
    (he : s(x, y) ∈ G.edgeFinset) : Even2Matching G (insert s(x, y) (M.erase e₀)) := by
  have hx1' : deg (M.erase e₀) x ≤ 1 := by
    rw [deg_erase he₀, ite_eq_right hx]
    exact hx1
  have hy1' : deg (M.erase e₀) y ≤ 1 := by
    rw [deg_erase he₀, ite_eq_left hy]
    have := hM.1.deg_le_two y
    omega
  exact even2_augment (even2_erase hM he₀) hxy hx1' hy1' hr he

omit [Fintype V] [DecidableEq V] in
/-- Reachability in the graph of an edge set grows with the edge set. -/
theorem reach_mono {M M' : Finset (Sym2 V)} (h : M ⊆ M') {x y : V}
    (hr : (edgeGraph M).Reachable x y) : (edgeGraph M').Reachable x y :=
  SimpleGraph.Reachable.mono (G := edgeGraph M) (G' := edgeGraph M')
    (SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.mpr h)) hr

omit [Fintype V] in
/-- If `M` has the edge `ab` and no other edge at `a` or `b`, then only `a` and `b` are reachable from
`a` in `M`. -/
theorem reach_mem_pair {M : Finset (Sym2 V)} {a b : V} (hab : a ≠ b) (h : s(a, b) ∈ M)
    (hda : deg M a ≤ 1) (hdb : deg M b ≤ 1) {y : V} (hr : (edgeGraph M).Reachable a y) :
    y = a ∨ y = b := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact Or.inl rfl
  | @tail c d _ hadj ih =>
      obtain ⟨hm, -⟩ := edgeGraph_adj.mp hadj
      rcases ih with hc | hc
      · rw [hc] at hm
        rcases eq_swap_or_eq (uniq_of_deg_le_one hda h mem_l hm mem_l) with ⟨-, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr h2.symm
        · exact absurd h2.symm hab
      · rw [hc] at hm
        rcases eq_swap_or_eq (uniq_of_deg_le_one hdb h mem_r hm mem_l) with ⟨h1, h2⟩ | ⟨h2, -⟩
        · exact absurd h1 hab
        · exact Or.inl h2.symm

/-- The Book Inequality argument: the edges of `G` whose vertices all have `M`-degree at most one
form a matching, and with the vertices of `M`-degree two they cover `G`. -/
theorem cover_and_matching {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : Even2Matching G M)
    (hmax : M.card = beta G) :
    Is2Cover G (degSet M 2) (G.edgeFinset.filter (fun e => ∀ a ∈ e, deg M a ≤ 1)) ∧
      2 * (G.edgeFinset.filter (fun e => ∀ a ∈ e, deg M a ≤ 1)).card ≤ (degSet M 1).card := by
  have hsub := hM.1.subset
  have hdeg1 : ∀ e ∈ G.edgeFinset.filter (fun e => ∀ a ∈ e, deg M a ≤ 1), ∀ w ∈ e, deg M w = 1 := by
    intro e he w hw
    have hw1 : deg M w ≤ 1 := (Finset.mem_filter.mp he).2 w hw
    by_contra h0
    have hw0 : deg M w = 0 := by omega
    obtain ⟨z, hz, hzw⟩ := exists_mem_ne (Finset.filter_subset _ _ he) hw
    exact no_augment hM hmax (Finset.filter_subset _ _ he) hw hz hzw.symm hw1
      ((Finset.mem_filter.mp he).2 z hz) (not_reach_of_deg_zero hzw.symm hw0)
  have hreachF : ∀ e ∈ G.edgeFinset.filter (fun e => ∀ a ∈ e, deg M a ≤ 1), ∀ w z : V, w ∈ e →
      z ∈ e → w ≠ z → (edgeGraph M).Reachable w z := by
    intro e he w z hw hz hwz
    by_contra hr
    exact no_augment hM hmax (Finset.filter_subset _ _ he) hw hz hwz
      ((Finset.mem_filter.mp he).2 w hw) ((Finset.mem_filter.mp he).2 z hz) hr
  have key : ∀ w p q : V, deg M w = 1 → deg M p = 1 → deg M q = 1 → w ≠ p → w ≠ q → p ≠ q →
      (edgeGraph M).Reachable w p → (edgeGraph M).Reachable w q → False := by
    intro w p q hw hp hq hwp hwq hpq r1 r2
    have hsub3 : {w, p, q} ⊆ (comp M w).filter (fun a => deg M a = 1) := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨mem_comp.mpr (SimpleGraph.Reachable.refl c), hw⟩
      · exact Finset.mem_filter.mpr ⟨mem_comp.mpr r1, hp⟩
      · exact Finset.mem_filter.mpr ⟨mem_comp.mpr r2, hq⟩
    have hcard := Finset.card_le_card hsub3
    rw [Finset.card_insert_of_notMem (by simp [hwp, hwq]), Finset.card_insert_of_notMem (by simp [hpq]),
      Finset.card_singleton] at hcard
    have := comp_degOne_le_two hM.1 w
    omega
  have hmatch : ∀ e ∈ G.edgeFinset.filter (fun e => ∀ a ∈ e, deg M a ≤ 1), ∀ e' ∈
      G.edgeFinset.filter (fun e => ∀ a ∈ e, deg M a ≤ 1), e ≠ e' → ∀ w ∈ e, w ∉ e' := by
    intro e he e' he' hne w hw hw'
    obtain ⟨p, hp, hwp⟩ := exists_mem_ne (Finset.filter_subset _ _ he) hw
    obtain ⟨q, hq, hwq⟩ := exists_mem_ne (Finset.filter_subset _ _ he') hw'
    refine key w p q (hdeg1 e he w hw) (hdeg1 e he p hp) (hdeg1 e' he' q hq) hwp.symm hwq.symm ?_
      (hreachF e he w p hw hp hwp.symm) (hreachF e' he' w q hw' hq hwq.symm)
    intro hpq
    apply hne
    have h1 : s(w, p) = e := eq_of_mem_mem hw hp hwp.symm
    have h2 : s(w, q) = e' := eq_of_mem_mem hw' hq hwq.symm
    rw [← h1, ← h2, hpq]
  have hFcard : 2 * (G.edgeFinset.filter (fun e => ∀ a ∈ e, deg M a ≤ 1)).card ≤
      (degSet M 1).card := by
    have hbi : (G.edgeFinset.filter (fun e => ∀ a ∈ e, deg M a ≤ 1)).biUnion endps ⊆ degSet M 1 := by
      intro a ha
      obtain ⟨e, he, ha'⟩ := Finset.mem_biUnion.mp ha
      exact mem_degSet.mpr (hdeg1 e he a (mem_endps.mp ha'))
    have hcard := Finset.card_le_card hbi
    have hpt : ∀ e ∈ G.edgeFinset.filter (fun e => ∀ a ∈ e, deg M a ≤ 1), (endps e).card = 2 := by
      intro e he
      induction e using Sym2.inductionOn with
      | _ x y =>
          exact endps_card (G.ne_of_adj ((SimpleGraph.mem_edgeSet G).mp
            ((SimpleGraph.mem_edgeFinset (G := G)).mp (Finset.filter_subset _ _ he))))
    have hsum2 : (∑ e ∈ G.edgeFinset.filter (fun e => ∀ a ∈ e, deg M a ≤ 1), (endps e).card) =
        2 * (G.edgeFinset.filter (fun e => ∀ a ∈ e, deg M a ≤ 1)).card := by
      rw [Finset.sum_congr rfl hpt]
      simp
      omega
    rw [Finset.card_biUnion] at hcard
    · rw [hsum2] at hcard
      exact hcard
    · intro e he e' he' hne
      show Disjoint (endps e) (endps e')
      rw [Finset.disjoint_left]
      intro a ha ha'
      exact hmatch e (Finset.mem_coe.mp he) e' (Finset.mem_coe.mp he') hne a
        (mem_endps.mp ha) (mem_endps.mp ha')
  refine ⟨⟨Finset.filter_subset _ _, ?_⟩, hFcard⟩
  intro e he
  by_cases hex : ∃ a ∈ e, a ∈ degSet M 2
  · exact Or.inl hex
  · refine Or.inr (Finset.mem_filter.mpr ⟨he, ?_⟩)
    intro a ha
    have h1 : deg M a ≠ 2 := fun h2 => hex ⟨a, ha, mem_degSet.mpr h2⟩
    have := hM.1.deg_le_two a
    omega

/-! ## The case of two vertices of degree one -/

/-- The cover of the case `|V₁| = 2` with the edge `ab` in `C` and the second vertex `p` of `a`'s edge
in `M` of degree two: the hub edge, both spokes at the vertices of degree two other than `p`, and the
edges `ab`, `ap`. -/
theorem cover_b (C : SimpleGraph V) (hC : C.CliqueFree 3) {M : Finset (Sym2 V)} (hM : Even2Matching C M)
    {a b p : V} (hab : a ≠ b) (hap : a ≠ p) (hbp : b ≠ p) (hda : deg M a = 1) (hdb : deg M b = 1)
    (hdp : deg M p = 2) (hno0 : ∀ z, 0 < deg M z) (habE : C.Adj a b) (hapE : C.Adj a p)
    (hcover : ∀ z, deg M z = 1 → z = a ∨ z = b) :
    ∃ X : Finset (Sym2 (V ⊕ Bool)), IsTriangleCover (book C) X ∧ X.card ≤ 2 * M.card - 1 := by
  have hnoBP : ¬ C.Adj b p := fun h => (hC {a, b, p}
    (SimpleGraph.is3Clique_iff.mpr ⟨a, b, p, habE, hapE, h, rfl⟩)).elim
  have hset : degSet M 1 = {a, b} := by
    ext z
    simp only [mem_degSet, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      rcases hcover z h with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact hda
      · exact hdb
  have hcard1 : (degSet M 1).card = 2 := by
    rw [hset, Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
  have hp2 : p ∈ degSet M 2 := mem_degSet.mpr hdp
  have hsum := handshake hM.1
  rw [hcard1] at hsum
  have hu : ∀ e ∈ C.edgeFinset, (∃ x ∈ e, x ∈ degSet M 2 \ {p}) ∨
      e ∈ ({s(a, b), s(a, p)} : Finset (Sym2 V)) := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
        by_cases hx2 : x ∈ degSet M 2 \ {p}
        · exact Or.inl ⟨x, mem_l, hx2⟩
        by_cases hy2 : y ∈ degSet M 2 \ {p}
        · exact Or.inl ⟨y, mem_r, hy2⟩
        have hxp : p = x ∨ a = x ∨ b = x := by
          by_cases hpx : p = x
          · exact Or.inl hpx
          · right
            have hx1 : deg M x = 1 := by
              have hne : deg M x ≠ 2 :=
                fun h2 => hx2 (Finset.mem_sdiff.mpr ⟨mem_degSet.mpr h2, Finset.notMem_singleton.mpr (Ne.symm hpx)⟩)
              have hle := hM.1.deg_le_two x
              have hpos := hno0 x
              omega
            rcases hcover x hx1 with h | h
            · exact Or.inl h.symm
            · exact Or.inr h.symm
        have hyp : p = y ∨ a = y ∨ b = y := by
          by_cases hpy : p = y
          · exact Or.inl hpy
          · right
            have hy1 : deg M y = 1 := by
              have hne : deg M y ≠ 2 :=
                fun h2 => hy2 (Finset.mem_sdiff.mpr ⟨mem_degSet.mpr h2, Finset.notMem_singleton.mpr (Ne.symm hpy)⟩)
              have hle := hM.1.deg_le_two y
              have hpos := hno0 y
              omega
            rcases hcover y hy1 with h | h
            · exact Or.inl h.symm
            · exact Or.inr h.symm
        have hxy : x ≠ y := C.ne_of_adj ((SimpleGraph.mem_edgeSet C).mp
          ((SimpleGraph.mem_edgeFinset (G := C)).mp he))
        have hadj : C.Adj x y :=
          (SimpleGraph.mem_edgeSet C).mp ((SimpleGraph.mem_edgeFinset (G := C)).mp he)
        rcases hxp with rfl | rfl | rfl <;> rcases hyp with rfl | rfl | rfl
        · exact absurd rfl hxy
        · have h1 : s(a, p) ∈ ({s(a, b), s(a, p)} : Finset (Sym2 V)) :=
            Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))
          rw [Sym2.eq_swap (a := p) (b := a)]
          exact Or.inr h1
        · exact absurd (SimpleGraph.Adj.symm hadj) hnoBP
        · exact Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))
        · exact absurd rfl hxy
        · exact Or.inr (Finset.mem_insert.mpr (Or.inl rfl))
        · exact absurd hadj hnoBP
        · have h1 : s(a, b) ∈ ({s(a, b), s(a, p)} : Finset (Sym2 V)) :=
            Finset.mem_insert.mpr (Or.inl rfl)
          rw [Sym2.eq_swap (a := b) (b := a)]
          exact Or.inr h1
        · exact absurd rfl hxy
  have hF : ({s(a, b), s(a, p)} : Finset (Sym2 V)) ⊆ C.edgeFinset := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | h
    · exact SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet _).mpr habE)
    · rw [Finset.mem_singleton.mp h]
      exact SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet _).mpr hapE)
  refine ⟨genCover (degSet M 2 \ {p}) (degSet M 2 \ {p}) {s(a, b), s(a, p)} {hubEdge},
    genCover_isTriangleCover C hC hF (Finset.singleton_subset_iff.mpr (hubEdge_mem C)) hu hu
      (fun _ => Or.inr (Or.inr (Finset.mem_singleton_self _))), ?_⟩
  have hc := genCover_card (degSet M 2 \ {p}) (degSet M 2 \ {p}) {s(a, b), s(a, p)} {hubEdge}
  have hps := Finset.card_sdiff_add_card_inter (s := degSet M 2) (t := ({p} : Finset V))
  have hpc : (degSet M 2 ∩ {p}).card = 1 := by
    rw [Finset.inter_singleton_of_mem hp2, Finset.card_singleton]
  have hne : s(a, b) ≠ s(a, p) := by
    intro h
    rcases (Sym2.mk_eq_mk_iff (p := (a, b)) (q := (a, p))).mp h with h1 | h1
    · exact hbp (congrArg Prod.snd h1)
    · exact hap (congrArg Prod.fst h1)
  have hF2 : ({s(a, b), s(a, p)} : Finset (Sym2 V)).card = 2 := by
    rw [Finset.card_insert_of_notMem (Finset.mem_singleton.not.mpr hne), Finset.card_singleton]
  have hE : ({hubEdge} : Finset (Sym2 (V ⊕ Bool))).card = 1 := Finset.card_singleton _
  omega

/-- The cover of the case `|V₁| = 2` without the edge `ab`: the hub edge and both spokes at every
vertex of `M`-degree two. -/
theorem cover_a (C : SimpleGraph V) (hC : C.CliqueFree 3) {M : Finset (Sym2 V)} (hM : Even2Matching C M)
    {a b : V} (hab : a ≠ b) (hda : deg M a = 1) (hdb : deg M b = 1) (hno0 : ∀ z, 0 < deg M z)
    (hcover : ∀ z, deg M z = 1 → z = a ∨ z = b) (hno : ¬ C.Adj a b) :
    ∃ X : Finset (Sym2 (V ⊕ Bool)), IsTriangleCover (book C) X ∧ X.card ≤ 2 * M.card - 1 := by
  have hset : degSet M 1 = {a, b} := by
    ext z
    simp only [mem_degSet, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      rcases hcover z h with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact hda
      · exact hdb
  have hcard1 : (degSet M 1).card = 2 := by
    rw [hset, Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
  have hsum := handshake hM.1
  rw [hcard1] at hsum
  have hu : ∀ e ∈ C.edgeFinset, (∃ x ∈ e, x ∈ degSet M 2) ∨ e ∈ (∅ : Finset (Sym2 V)) := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
        by_cases hx2 : x ∈ degSet M 2
        · exact Or.inl ⟨x, mem_l, hx2⟩
        by_cases hy2 : y ∈ degSet M 2
        · exact Or.inl ⟨y, mem_r, hy2⟩
        exfalso
        have hx1 : deg M x = 1 := by
          have hle := hM.1.deg_le_two x
          have hpos := hno0 x
          have hne : deg M x ≠ 2 := fun h2 => hx2 (mem_degSet.mpr h2)
          omega
        have hy1 : deg M y = 1 := by
          have hle := hM.1.deg_le_two y
          have hpos := hno0 y
          have hne : deg M y ≠ 2 := fun h2 => hy2 (mem_degSet.mpr h2)
          omega
        have hxy : x = a ∨ x = b := by
          rcases hcover x hx1 with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hyx : y = a ∨ y = b := by
          rcases hcover y hy1 with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hadj : C.Adj x y :=
          (SimpleGraph.mem_edgeSet C).mp ((SimpleGraph.mem_edgeFinset (G := C)).mp he)
        have hxy' : x ≠ y := C.ne_of_adj hadj
        rcases hxy with rfl | rfl <;> rcases hyx with rfl | rfl
        · exact hxy' rfl
        · exact hno hadj
        · exact hno (SimpleGraph.Adj.symm hadj)
        · exact hxy' rfl
  refine ⟨genCover (degSet M 2) (degSet M 2) ∅ {hubEdge},
    genCover_isTriangleCover C hC (by simp) (Finset.singleton_subset_iff.mpr (hubEdge_mem C)) hu hu
      (fun _ => Or.inr (Or.inr (Finset.mem_singleton_self _))), ?_⟩
  have hc := genCover_card (degSet M 2) (degSet M 2) ∅ {hubEdge}
  simp only [Finset.card_empty, Finset.card_singleton] at hc
  omega

/-! ## The swap -/

/-- One endpoint `a` of the single path of `M` has a neighbour `w` of `M`-degree two: swap the edge
of `M` at `w` for `aw`.  The new maximum 2-matching has `w₁` (the other vertex of the swapped edge)
and `b` as its vertices of degree one, and the edge `w₁b` either is not an edge of `C`, or `w` plays
the role of the vertex `p` of degree two. -/
theorem swap_case (C : SimpleGraph V) (hC : C.CliqueFree 3) {M : Finset (Sym2 V)} (hM : Even2Matching C M)
    (hmax : M.card = beta C) {a b w : V} (hab : a ≠ b) (habE : C.Adj a b) (he_ab : s(a, b) ∈ M)
    (hda : deg M a = 1) (hdb : deg M b = 1) (hcover : ∀ z, deg M z = 1 → z = a ∨ z = b)
    (hno0 : ∀ z, 0 < deg M z) (haw : C.Adj a w) (hdw : deg M w = 2) :
    ∃ X : Finset (Sym2 (V ⊕ Bool)), IsTriangleCover (book C) X ∧ X.card ≤ 2 * M.card - 1 := by
  have huniq : ∀ e ∈ M, a ∈ e → e = s(a, b) :=
    fun e he hae => (uniq_of_deg_le_one (le_of_eq hda) he_ab mem_l he hae).symm
  have huniqb : ∀ e ∈ M, b ∈ e → e = s(a, b) :=
    fun e he hbe => (uniq_of_deg_le_one (le_of_eq hdb) he_ab mem_r he hbe).symm
  have hwa : w ≠ a := fun h => by rw [h] at hdw; omega
  have hwb : w ≠ b := fun h => by rw [h] at hdw; omega
  have habE' : s(a, b) ∈ C.edgeFinset :=
    SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet _).mpr habE)
  have hwab : w ∉ s(a, b) := by
    intro h
    rcases Sym2.mem_iff.mp h with h | h
    · exact hwa h
    · exact hwb h
  obtain ⟨e_w, he_w, hwe⟩ := exists_edge_of_deg_pos (show 0 < deg M w by omega)
  have hew_ab : e_w ≠ s(a, b) := fun h => hwab (by rw [← h]; exact hwe)
  have hnotdiag : ¬ e_w.IsDiag := SimpleGraph.not_isDiag_of_mem_edgeFinset (hM.1.subset he_w)
  set w₁ := Sym2.Mem.other hwe with hw₁def
  have heq : s(w, w₁) = e_w := Sym2.other_spec hwe
  have hw₁e : w₁ ∈ e_w := Sym2.other_mem hwe
  have hw₁w : w₁ ≠ w := Sym2.other_ne hnotdiag hwe
  have hnot_in : w₁ ∉ ({a, b} : Finset V) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · exact hew_ab (huniq e_w he_w (h ▸ hw₁e))
    · exact hew_ab (huniqb e_w he_w (h ▸ hw₁e))
  have hw₁a : w₁ ≠ a := fun h => hnot_in (Finset.mem_insert.mpr (Or.inl h))
  have hw₁b : w₁ ≠ b := fun h => hnot_in (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
  have hdw₁ : deg M w₁ = 2 := by
    have hpos : 0 < deg M w₁ := deg_pos_of_mem he_w hw₁e
    have hne : deg M w₁ ≠ 1 := by
      intro h1
      rcases hcover w₁ h1 with h | h
      · exact hw₁a h
      · exact hw₁b h
    have hle := hM.1.deg_le_two w₁
    omega
  -- the new matching
  have hawE : s(a, w) ∈ C.edgeFinset :=
    SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet _).mpr haw)
  have hawM : s(a, w) ∉ M := by
    intro hm
    rcases eq_swap_or_eq (huniq s(a, w) hm mem_l) with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact hwb h2
    · exact hab h1
  have haew : a ∉ e_w := fun h => hew_ab (huniq e_w he_w h)
  have hreach : ¬ (edgeGraph (M.erase e_w)).Reachable a w := by
    intro hr
    rcases reach_mem_pair hab he_ab (le_of_eq hda) (le_of_eq hdb)
      (reach_mono (Finset.erase_subset e_w M) hr) with h | h
    · exact hwa h
    · exact hwb h
  have hM' : Even2Matching C (insert s(a, w) (M.erase e_w)) :=
    even2_swap' hM he_w hwa.symm hwe haew (le_of_eq hda) hreach hawE
  have hnotMem : s(a, w) ∉ M.erase e_w := fun hm => hawM ((Finset.mem_erase.mp hm).2)
  have hcardM' : (insert s(a, w) (M.erase e_w)).card = M.card := by
    rw [Finset.card_insert_of_notMem hnotMem, Finset.card_erase_of_mem he_w]
    have h1 : 1 ≤ M.card := by
      have := Finset.card_le_card (Finset.singleton_subset_iff.mpr he_ab)
      simpa using this
    omega
  have hmax' : (insert s(a, w) (M.erase e_w)).card = beta C := by rw [hcardM']; exact hmax
  -- the degrees in the new matching
  have hbna : b ∉ s(a, w) := by
    intro hb
    rcases Sym2.mem_iff.mp hb with h | h
    · exact hab h.symm
    · exact hwb h.symm
  have hbnb : b ∉ e_w := fun h => hew_ab (huniqb e_w he_w h)
  have hw₁naw : w₁ ∉ s(a, w) := by
    intro h
    rcases Sym2.mem_iff.mp h with h | h
    · exact hw₁a h
    · exact hw₁w h
  have hwins : w ∈ s(a, w) := mem_r (a := a) (b := w)
  have hains : a ∈ s(a, w) := mem_l (a := a) (b := w)
  have hdw₁' : deg (insert s(a, w) (M.erase e_w)) w₁ = 1 := by
    rw [deg_insert hnotMem, ite_eq_right hw₁naw, deg_erase he_w, ite_eq_left hw₁e]
    omega
  have hdb' : deg (insert s(a, w) (M.erase e_w)) b = 1 := by
    rw [deg_insert hnotMem, ite_eq_right hbna, deg_erase he_w, ite_eq_right hbnb]
    exact hdb
  have hda' : deg (insert s(a, w) (M.erase e_w)) a = 2 := by
    rw [deg_insert hnotMem, ite_eq_left hains, deg_erase he_w, ite_eq_right haew]
    omega
  have hdw' : deg (insert s(a, w) (M.erase e_w)) w = 2 := by
    rw [deg_insert hnotMem, ite_eq_left hwins, deg_erase he_w, ite_eq_left hwe]
    omega
  have hsame : ∀ z : V, z ≠ w → z ≠ a → z ≠ w₁ →
      deg (insert s(a, w) (M.erase e_w)) z = deg M z := by
    intro z hzw hza hzw₁
    have h1 : z ∉ s(a, w) := by
      intro h
      rcases Sym2.mem_iff.mp h with h | h
      · exact hza h
      · exact hzw h
    have h2 : z ∉ e_w := by
      intro h
      rw [← heq] at h
      rcases Sym2.mem_iff.mp h with h | h
      · exact hzw h
      · exact hzw₁ h
    rw [deg_insert hnotMem, ite_eq_right h1, deg_erase he_w, ite_eq_right h2]
  have hnotW : ∀ z : V, ¬ (z = w ∨ z = a ∨ z = w₁) → z ≠ w := fun _z hz h => hz (Or.inl h)
  have hcover' : ∀ z, deg (insert s(a, w) (M.erase e_w)) z = 1 → z = w₁ ∨ z = b := by
    intro z hz
    by_cases hcase : z = w ∨ z = a ∨ z = w₁
    · rcases hcase with h | h | h
      · rw [h] at hz; omega
      · rw [h] at hz; omega
      · exact Or.inl h
    · have hzM : deg M z = 1 := by
        rw [← hsame z (hnotW z hcase) (fun h => hcase (Or.inr (Or.inl h)))
          (fun h => hcase (Or.inr (Or.inr h)))]
        exact hz
      rcases hcover z hzM with h | h
      · exact absurd h (fun h' => hcase (Or.inr (Or.inl h')))
      · exact Or.inr h
  have hno0' : ∀ z, 0 < deg (insert s(a, w) (M.erase e_w)) z := by
    intro z
    by_cases hcase : z = w ∨ z = a ∨ z = w₁
    · rcases hcase with h | h | h
      · rw [h]; omega
      · rw [h]; omega
      · rw [h]; omega
    · rw [hsame z (hnotW z hcase) (fun h => hcase (Or.inr (Or.inl h)))
        (fun h => hcase (Or.inr (Or.inr h)))]
      exact hno0 z
  have he_wC : e_w ∈ C.edgeFinset := hM.1.subset he_w
  have hAdjw₁w : C.Adj w₁ w := by
    rw [← heq] at he_wC
    exact SimpleGraph.Adj.symm ((SimpleGraph.mem_edgeSet C).mp
      ((SimpleGraph.mem_edgeFinset (G := C)).mp he_wC))
  by_cases hw1b : C.Adj w₁ b
  · obtain ⟨X, hX, hcard⟩ :=
      cover_b C hC hM' hw₁b hw₁w hwb.symm hdw₁' hdb' hdw' hno0' hw1b hAdjw₁w hcover'
    exact ⟨X, hX, by rw [hcardM'] at hcard; exact hcard⟩
  · obtain ⟨X, hX, hcard⟩ := cover_a C hC hM' hw₁b hdw₁' hdb' hno0' hcover' hw1b
    exact ⟨X, hX, by rw [hcardM'] at hcard; exact hcard⟩

/-- A 2-matching without odd cycles of a subgraph, as a 2-matching of the larger graph. -/
theorem even2_mono_graph {G H : SimpleGraph V} {M : Finset (Sym2 V)} (hM : Even2Matching G M)
    (hsub : M ⊆ H.edgeFinset) : Even2Matching H M :=
  ⟨⟨hsub, hM.1.deg_le_two⟩, hM.2⟩

/-- **The case `|V₁| = 2`.**  The vertices of `M`-degree one are `a` and `b`, the edge `ab` lies in
`C`, and `C` has a third vertex. -/
theorem cover_two_endpoints (C : SimpleGraph V) (hC : C.CliqueFree 3) {M : Finset (Sym2 V)}
    (hM : Even2Matching C M) (hmax : M.card = beta C) {a b : V} (hab : a ≠ b)
    (hda : deg M a = 1) (hdb : deg M b = 1) (hcover : ∀ z, deg M z = 1 → z = a ∨ z = b)
    (hno0 : ∀ z, 0 < deg M z) (hex : ∃ z, z ≠ a ∧ z ≠ b) (habE : C.Adj a b) :
    ∃ X : Finset (Sym2 (V ⊕ Bool)), IsTriangleCover (book C) X ∧ X.card ≤ 2 * M.card - 1 := by
  obtain ⟨e_a, he_a, hae⟩ := exists_edge_of_deg_pos (show 0 < deg M a by omega)
  have hnotdiag : ¬ e_a.IsDiag := SimpleGraph.not_isDiag_of_mem_edgeFinset (hM.1.subset he_a)
  have heq : s(a, Sym2.Mem.other hae) = e_a := Sym2.other_spec hae
  have hpe : Sym2.Mem.other hae ∈ e_a := Sym2.other_mem hae
  have hpa : Sym2.Mem.other hae ≠ a := Sym2.other_ne hnotdiag hae
  by_cases hpb : Sym2.Mem.other hae = b
  · -- the single path of `M` is the edge `ab`
    have he_ab : s(a, b) ∈ M := by
      have h0 : s(a, Sym2.Mem.other hae) ∈ M := by rw [heq]; exact he_a
      rw [hpb] at h0
      exact h0
    by_cases hwa : ∃ w, C.Adj a w ∧ deg M w = 2
    · obtain ⟨w, haw, hdw⟩ := hwa
      exact swap_case C hC hM hmax hab habE he_ab hda hdb hcover hno0 haw hdw
    by_cases hwb : ∃ w, C.Adj b w ∧ deg M w = 2
    · obtain ⟨w, hbw, hdw⟩ := hwb
      exact swap_case C hC hM hmax hab.symm (SimpleGraph.Adj.symm habE)
        (by rw [Sym2.eq_swap]; exact he_ab) hdb hda (fun z hz => by
          rcases hcover z hz with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl rfl) hno0 hbw hdw
    · -- `a` and `b` are adjacent only to each other
      have hanb : ∀ x, C.Adj a x → x = b := by
        intro x hax
        by_contra hxb
        have hxa : x ≠ a := (C.ne_of_adj hax).symm
        have hx1 : deg M x = 1 := by
          have hpos := hno0 x
          have hle := hM.1.deg_le_two x
          have hne : deg M x ≠ 2 := fun h2 => hwa ⟨x, hax, h2⟩
          omega
        rcases hcover x hx1 with h | h
        · exact hxa h
        · exact hxb h
      have hbnb : ∀ x, C.Adj b x → x = a := by
        intro x hbx
        by_contra hxa
        have hxb : x ≠ b := (C.ne_of_adj hbx).symm
        have hx1 : deg M x = 1 := by
          have hpos := hno0 x
          have hle := hM.1.deg_le_two x
          have hne : deg M x ≠ 2 := fun h2 => hwb ⟨x, hbx, h2⟩
          omega
        rcases hcover x hx1 with h | h
        · exact hxa h
        · exact hxb h
      obtain ⟨z, hza, hzb⟩ := hex
      obtain ⟨e₁, he₁, hze⟩ := exists_edge_of_deg_pos (hno0 z)
      have he₁ab : e₁ ≠ s(a, b) := by
        intro h
        rw [h] at hze
        rcases Sym2.mem_iff.mp hze with h | h
        · exact hza h
        · exact hzb h
      have hcard2 : 2 ≤ M.card := by
        have h2e : insert (s(a, b)) ({e₁} : Finset (Sym2 V)) ⊆ M :=
          Finset.insert_subset he_ab (Finset.singleton_subset_iff.mpr he₁)
        have h2c := Finset.card_le_card h2e
        rw [Finset.card_insert_of_notMem (s := ({e₁} : Finset (Sym2 V)))
          (Finset.notMem_singleton.mpr (fun h => he₁ab h.symm))] at h2c
        simp only [Finset.card_singleton] at h2c
        omega
      -- the rest of the core: the core with the edge `ab` removed
      obtain ⟨C', hC'⟩ : ∃ C' : SimpleGraph V, C' = C.deleteEdges {s(a, b)} := ⟨_, rfl⟩
      have hC'adj : ∀ x y : V, C'.Adj x y ↔ (C.Adj x y ∧ s(x, y) ≠ s(a, b)) := by
        intro x y
        rw [hC', SimpleGraph.deleteEdges_adj, Set.notMem_singleton_iff]
      have hC'mem : ∀ e : Sym2 V, e ∈ C'.edgeFinset ↔ (e ∈ C.edgeFinset ∧ e ≠ s(a, b)) := by
        intro e
        induction e using Sym2.inductionOn with
        | _ x y =>
            constructor
            · intro he
              obtain ⟨h2, h3⟩ := (hC'adj x y).mp
                ((SimpleGraph.mem_edgeSet C').mp ((SimpleGraph.mem_edgeFinset (G := C')).mp he))
              exact ⟨SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet C).mpr h2), h3⟩
            · rintro ⟨he, hne⟩
              have h2 : C.Adj x y :=
                (SimpleGraph.mem_edgeSet C).mp ((SimpleGraph.mem_edgeFinset (G := C)).mp he)
              exact SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet C').mpr
                ((hC'adj x y).mpr ⟨h2, hne⟩))
      have hsubCE : C'.edgeFinset ⊆ C.edgeFinset := fun e he => (hC'mem e).mp he |>.1
      have hM' : Even2Matching C' (M.erase s(a, b)) :=
        even2_mono_graph (even2_erase hM he_ab) (fun e he => (hC'mem e).mpr
          ⟨hM.1.subset ((Finset.erase_subset _ _) he), (Finset.mem_erase.mp he).1⟩)
      have hne' : C'.edgeFinset.Nonempty := ⟨e₁, (hC'mem e₁).mpr ⟨hM.1.subset he₁, he₁ab⟩⟩
      have habE' : s(a, b) ∈ C.edgeFinset :=
        SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet _).mpr habE)
      -- the largest 2-matching of the rest has at most |M| - 1 edges: no edge of the rest meets
      -- `a` or `b`, so the edge `ab` can be added to it
      have hbeta : beta C' ≤ M.card - 1 := by
        obtain ⟨N, hN, hNc⟩ := beta_spec C'
        obtain ⟨h2, red, blue, hred, hblue, hdisj, hunion⟩ := hN
        have hnotouchN : ∀ e ∈ N, ∀ x ∈ e, x ≠ a ∧ x ≠ b := by
          intro e he x hx
          obtain ⟨heC, hne⟩ := (hC'mem e).mp (h2.subset he)
          induction e using Sym2.inductionOn with
          | _ u v =>
              have hadj : C.Adj u v :=
                (SimpleGraph.mem_edgeSet C).mp ((SimpleGraph.mem_edgeFinset (G := C)).mp heC)
              have key : u = a ∨ u = b ∨ v = a ∨ v = b → s(u, v) = s(a, b) := by
                rintro (h | h | h | h)
                · rw [h, hanb v (h ▸ hadj)]
                · rw [h, hbnb v (h ▸ hadj)]
                  exact Sym2.eq_swap
                · rw [h, hanb u (h ▸ SimpleGraph.Adj.symm hadj)]
                  exact Sym2.eq_swap
                · rw [h, hbnb u (h ▸ SimpleGraph.Adj.symm hadj)]
              rcases Sym2.mem_iff.mp hx with h | h
              · exact ⟨fun hxa => hne (key (Or.inl (h.symm.trans hxa))),
                  fun hxb => hne (key (Or.inr (Or.inl (h.symm.trans hxb))))⟩
              · exact ⟨fun hxa => hne (key (Or.inr (Or.inr (Or.inl (h.symm.trans hxa))))),
                  fun hxb => hne (key (Or.inr (Or.inr (Or.inr (h.symm.trans hxb)))))⟩
        have hna : a ∉ ends N := fun ha => by
          obtain ⟨e, he, hae'⟩ := mem_ends.mp ha
          exact (hnotouchN e he a hae').1 rfl
        have hnb : b ∉ ends N := fun hb => by
          obtain ⟨e, he, hbe'⟩ := mem_ends.mp hb
          exact (hnotouchN e he b hbe').2 rfl
        have hdega : deg N a = 0 := by
          by_contra hcon
          obtain ⟨e, he, hae'⟩ := exists_edge_of_deg_pos (Nat.pos_of_ne_zero hcon)
          exact hna (mem_of_mem_edge he hae')
        have hdegb : deg N b = 0 := by
          by_contra hcon
          obtain ⟨e, he, hbe'⟩ := exists_edge_of_deg_pos (Nat.pos_of_ne_zero hcon)
          exact hnb (mem_of_mem_edge he hbe')
        have hNab : s(a, b) ∉ N := fun hm => hna (mem_of_mem_edge hm mem_l)
        have hfree' : ∀ x ∈ s(a, b), ∀ e ∈ red, x ∉ e := by
          intro x hx e he
          have heN : e ∈ N := by rw [← hunion]; exact Finset.mem_union_left _ he
          rcases Sym2.mem_iff.mp hx with h | h
          · rw [h]
            exact fun ha => (hnotouchN e heN a ha).1 rfl
          · rw [h]
            exact fun hb => (hnotouchN e heN b hb).2 rfl
        have hM'' : Even2Matching C (insert s(a, b) N) := by
          refine ⟨⟨?_, ?_⟩, insert s(a, b) red, blue, isMatchingEdges_insert hred hfree', hblue,
            Finset.disjoint_insert_left.mpr ⟨?_, hdisj⟩, ?_⟩
          · exact Finset.insert_subset habE' (h2.subset.trans hsubCE)
          · intro v
            by_cases hv : v ∈ s(a, b)
            · rcases Sym2.mem_iff.mp hv with h | h
              · rw [h, deg_insert hNab, ite_eq_left mem_l]
                omega
              · rw [h, deg_insert hNab, ite_eq_left mem_r]
                omega
            · rw [deg_insert hNab, ite_eq_right hv]
              exact h2.deg_le_two v
          · intro hb
            exact hNab (by rw [← hunion]; exact Finset.mem_union_right _ hb)
          · rw [Finset.insert_union, ← hunion]
        have hle := le_beta hM''
        rw [Finset.card_insert_of_notMem hNab, hNc] at hle
        have hpos : 1 ≤ M.card := by
          have := Finset.card_le_card (Finset.singleton_subset_iff.mpr he_ab)
          simpa using this
        omega
      -- the Book Inequality on the rest
      have hbi := book_inequality_thm (G := C') hne'
      obtain ⟨S', F', hcov', hfc'⟩ := f_spec C'
      have hu : ∀ e ∈ C.edgeFinset, (∃ x ∈ e, x ∈ S') ∨ e ∈ insert s(a, b) F' := by
        intro e he
        by_cases heab : e = s(a, b)
        · exact Or.inr (by rw [heab]; exact Finset.mem_insert_self _ _)
        · have he' : e ∈ C'.edgeFinset := (hC'mem e).mpr ⟨he, heab⟩
          rcases hcov'.covers e he' with ⟨x, hx, hxS⟩ | hF'
          · exact Or.inl ⟨x, hx, hxS⟩
          · exact Or.inr (Finset.mem_insert_of_mem hF')
      have hF : insert s(a, b) F' ⊆ C.edgeFinset := by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | he
        · exact habE'
        · exact hsubCE (hcov'.sub he)
      refine ⟨genCover S' S' (insert s(a, b) F') {hubEdge},
        genCover_isTriangleCover C hC hF (Finset.singleton_subset_iff.mpr (hubEdge_mem C)) hu hu
          (fun _ => Or.inr (Or.inr (Finset.mem_singleton_self _))), ?_⟩
      have hc := genCover_card S' S' (insert s(a, b) F') {hubEdge}
      have hins : (insert s(a, b) F').card ≤ F'.card + 1 := Finset.card_insert_le _ _
      simp only [Finset.card_singleton] at hc
      have hpos : 1 ≤ M.card := by
        have := Finset.card_le_card (Finset.singleton_subset_iff.mpr he_ab)
        simpa using this
      have hbi2 : 2 * S'.card + F'.card ≤ 2 * M.card - 3 := by
        have h1 : 2 * S'.card + F'.card ≤ 2 * beta C' - 1 := by rw [← hfc']; exact hbi
        omega
      have hbi3 : (insert s(a, b) F').card + 2 * S'.card + 2 ≤ 2 * M.card := by omega
      omega
  · -- the second vertex of a's edge has degree two
    have hdp : deg M (Sym2.Mem.other hae) = 2 := by
      have hpos : 0 < deg M (Sym2.Mem.other hae) := deg_pos_of_mem he_a hpe
      have hne : deg M (Sym2.Mem.other hae) ≠ 1 := by
        intro h1
        rcases hcover _ h1 with h | h
        · exact hpa h
        · exact hpb h
      have hle := hM.1.deg_le_two (Sym2.Mem.other hae)
      omega
    have hapE : C.Adj a (Sym2.Mem.other hae) := by
      have : s(a, Sym2.Mem.other hae) ∈ C.edgeFinset := by rw [heq]; exact hM.1.subset he_a
      exact (SimpleGraph.mem_edgeSet C).mp ((SimpleGraph.mem_edgeFinset (G := C)).mp this)
    exact cover_b C hC hM hab hpa.symm (fun h => hpb h.symm) hda hdb hdp hno0 habE hapE hcover

/-! ## The cover when every vertex lies on the matching -/

/-- If every vertex of `C` lies on the maximum 2-matching `M` without odd cycles, and `C` has more
than two vertices, then `book C` has a triangle cover of size at most `2 * |M| - 1`. -/
theorem strict_cover_no_isolated (C : SimpleGraph V) (hC : C.CliqueFree 3) {M : Finset (Sym2 V)}
    (hM : Even2Matching C M) (hmax : M.card = beta C) (hno0 : ∀ z, 0 < deg M z)
    (hV : Fintype.card V ≠ 2) :
    ∃ X : Finset (Sym2 (V ⊕ Bool)), IsTriangleCover (book C) X ∧ X.card ≤ 2 * M.card - 1 := by
  have hsum := handshake hM.1
  by_cases h4 : 4 ≤ (degSet M 1).card
  · obtain ⟨hcov, hF⟩ := cover_and_matching hM hmax
    refine ⟨genCover (degSet M 2) (degSet M 2) _ {hubEdge},
      genCover_isTriangleCover C hC hcov.sub (Finset.singleton_subset_iff.mpr (hubEdge_mem C))
        (fun e he => hcov.covers e he) (fun e he => hcov.covers e he)
        (fun _ => Or.inr (Or.inr (Finset.mem_singleton_self _))), ?_⟩
    have hc := genCover_card (degSet M 2) (degSet M 2)
      (C.edgeFinset.filter (fun e => ∀ a ∈ e, deg M a ≤ 1)) {hubEdge}
    simp only [Finset.card_singleton] at hc
    omega
  have h2 : (degSet M 1).card = 0 ∨ (degSet M 1).card = 2 := by omega
  rcases h2 with h0 | h0
  · -- every vertex has degree two
    cases isEmpty_or_nonempty V with
    | inl hE =>
        refine ⟨∅, ⟨by simp, fun t ht => ?_⟩, Nat.zero_le _⟩
        obtain ⟨hcard, -⟩ := ht
        have h0' : Fintype.card V = 0 := (Fintype.card_eq_zero_iff (α := V)).mpr hE
        have h1 : Fintype.card (V ⊕ Bool) = 2 := by rw [Fintype.card_sum, h0']; simp
        have h2 := Finset.card_le_univ (s := t) (α := V ⊕ Bool)
        simp only [h1] at h2
        omega
    | inr hN =>
        obtain ⟨z⟩ := hN
        obtain ⟨e₀, he₀, -⟩ := exists_edge_of_deg_pos (hno0 z)
        obtain ⟨x₀, y₀, heq, hxy⟩ := exists_endpoints (hM.1.subset he₀)
        subst heq
        have hall : ∀ z, deg M z = 2 := by
          intro z
          have h1 : deg M z ≠ 1 := by
            intro h1
            have hm : z ∈ degSet M 1 := mem_degSet.mpr h1
            rw [Finset.card_eq_zero.mp h0] at hm
            exact absurd hm (Finset.notMem_empty z)
          have hle := hM.1.deg_le_two z
          have hpos := hno0 z
          omega
        have hall' : degSet M 2 = Finset.univ := by
          ext z
          simp only [mem_degSet, Finset.mem_univ, iff_true]
          exact hall z
        have hu : ∀ e ∈ C.edgeFinset, (∃ x ∈ e, x ∈ Finset.univ) ∨
            e ∈ ({s(x₀, y₀)} : Finset (Sym2 V)) := fun e _ =>
          Or.inl ⟨e.out.1, Sym2.out_fst_mem e, Finset.mem_univ _⟩
        have hv : ∀ e ∈ C.edgeFinset, (∃ x ∈ e, x ∈ Finset.univ \ {x₀, y₀}) ∨
            e ∈ ({s(x₀, y₀)} : Finset (Sym2 V)) := by
          intro e he
          induction e using Sym2.inductionOn with
          | _ x y =>
              by_cases hx : x ∈ ({x₀, y₀} : Finset V)
              · by_cases hy : y ∈ ({x₀, y₀} : Finset V)
                · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
                  have hxy' : x ≠ y := C.ne_of_adj ((SimpleGraph.mem_edgeSet C).mp
                    ((SimpleGraph.mem_edgeFinset (G := C)).mp he))
                  rcases hx with h | h <;> rcases hy with h' | h'
                  · exact absurd (h.trans h'.symm) hxy'
                  · rw [h, h']
                    exact Or.inr (Finset.mem_singleton_self _)
                  · rw [h, h']
                    refine Or.inr ?_
                    rw [Sym2.eq_swap (a := y₀) (b := x₀)]
                    exact Finset.mem_singleton_self _
                  · exact absurd (h.trans h'.symm) hxy'
                · exact Or.inl ⟨y, mem_r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩
              · exact Or.inl ⟨x, mem_l, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩
        have he₀C : s(x₀, y₀) ∈ C.edgeFinset := hM.1.subset he₀
        refine ⟨genCover Finset.univ (Finset.univ \ {x₀, y₀}) {s(x₀, y₀)} ∅,
          genCover_isTriangleCover C hC (Finset.singleton_subset_iff.mpr he₀C) (by simp) hu hv
            (fun _ => Or.inl (Finset.mem_univ _)), ?_⟩
        have hc := genCover_card Finset.univ (Finset.univ \ {x₀, y₀}) {s(x₀, y₀)} ∅
        simp only [Finset.card_singleton, Finset.card_empty] at hc
        rw [Finset.card_univ] at hc
        have hcard := Finset.card_sdiff_add_card_inter (s := (Finset.univ : Finset V))
          (t := ({x₀, y₀} : Finset V))
        rw [Finset.card_univ] at hcard
        have hcard' : (Finset.univ ∩ ({x₀, y₀} : Finset V)).card = 2 := by
          rw [Finset.univ_inter, Finset.card_insert_of_notMem (by simp [hxy]), Finset.card_singleton]
        rw [h0] at hsum
        rw [hall'] at hsum
        simp only [Finset.card_univ] at hsum
        omega
  · -- two vertices of degree one
    obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp h0
    have hda : deg M a = 1 :=
      mem_degSet.mp (by rw [hset]; exact Finset.mem_insert_self a {b})
    have hdb : deg M b = 1 :=
      mem_degSet.mp (by rw [hset]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hcover : ∀ z, deg M z = 1 → z = a ∨ z = b := by
      intro z hz
      have hm : z ∈ ({a, b} : Finset V) := by rw [← hset]; exact mem_degSet.mpr hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm
    have hex : ∃ z, z ≠ a ∧ z ≠ b := by
      by_contra hcon
      push Not at hcon
      have hsub : (Finset.univ : Finset V) ⊆ {a, b} := by
        intro z _
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases Classical.em (z = a) with h | h
        · exact Or.inl h
        · exact Or.inr (hcon z h)
      have h1 : (Finset.univ : Finset V).card ≤ ({a, b} : Finset V).card := Finset.card_le_card hsub
      rw [Finset.card_univ, Finset.card_insert_of_notMem (s := ({b} : Finset V)) (by simp [hab]),
        Finset.card_singleton] at h1
      have h2 := Finset.card_le_card (Finset.subset_univ ({a, b} : Finset V))
      rw [Finset.card_insert_of_notMem (s := ({b} : Finset V)) (by simp [hab]), Finset.card_singleton,
        Finset.card_univ] at h2
      exact hV (le_antisymm h1 h2)
    by_cases habE : C.Adj a b
    · exact cover_two_endpoints C hC hM hmax hab hda hdb hcover hno0 hex habE
    · exact cover_a C hC hM hab hda hdb hno0 hcover habE

/-! ## The Strict Book Lemma -/

/-- The triangle cover of the proof, bounded by `2 * k - 1` for any bound `k` on the triangle packings
of the book. -/
theorem strict_book_cover_le (C : SimpleGraph V) (hC : C.CliqueFree 3) (hne : C.edgeFinset.Nonempty)
    (hV : Fintype.card V ≠ 2) {k : ℕ} (hk : ∀ T, (book C).IsTrianglePacking T → T.card ≤ k) :
    ∃ X : Finset (Sym2 (V ⊕ Bool)), IsTriangleCover (book C) X ∧ X.card ≤ 2 * k - 1 := by
  obtain ⟨M, hM, hmax⟩ := beta_spec C
  by_cases hz : ∃ z, z ∉ ends M
  · obtain ⟨z, hz⟩ := hz
    have hk' : M.card + 1 ≤ k := card_le_of_uncovered C hk hM hz
    obtain ⟨S, F, hcov, hfc⟩ := f_spec C
    have hbi := book_inequality_thm (G := C) hne
    refine ⟨bookCover S F, ⟨bookCover_mem C hcov.sub, fun t ht => bookCover_meets C hC hcov ht⟩, ?_⟩
    have hc := bookCover_card S F
    rw [hfc, ← hmax] at hbi
    omega
  · have hno0 : ∀ z, 0 < deg M z := by
      intro z
      have hz' : z ∈ ends M := by
        by_contra hc
        exact hz ⟨z, hc⟩
      obtain ⟨e, he, hze⟩ := mem_ends.mp hz'
      exact deg_pos_of_mem he hze
    obtain ⟨X, hX, hcard⟩ := strict_cover_no_isolated C hC hM hmax hno0 hV
    have hkM : M.card ≤ k := by
      obtain ⟨red, blue, hP, hcard', -⟩ := bookPacking_spec C hM
      have h := hk _ hP
      rw [bookPacking_card, ← hcard'] at h
      exact h
    exact ⟨X, hX, by omega⟩

/-- **Strict Book Lemma.**  For every triangle-free `C` with an edge and more than two vertices,
`tau (book C) ≤ 2 * nu (book C) - 1`. -/
theorem strict_book_lemma_thm (C : SimpleGraph V) (hC : C.CliqueFree 3) (hne : C.edgeFinset.Nonempty)
    (hV : Fintype.card V ≠ 2) : tau (book C) ≤ 2 * nu (book C) - 1 := by
  obtain ⟨X, hX, hcard⟩ := strict_book_cover_le C hC hne hV (fun T hT => le_nu hT)
  exact le_trans (tau_le hX) hcard

/-- **The upstream shape.**  If every triangle packing of `book C` has at most `k` members, `book C`
can be made triangle-free by deleting at most `2 * k - 1` edges. -/
theorem strict_book_erdos_167_thm (C : SimpleGraph V) (hC : C.CliqueFree 3) (hne : C.edgeFinset.Nonempty)
    (hV : Fintype.card V ≠ 2) (k : ℕ) (hk : ∀ T, (book C).IsTrianglePacking T → T.card ≤ k) :
    (book C).CanBeMadeTriangleFree (2 * k - 1) := by
  obtain ⟨X, hX, hcard⟩ := strict_book_cover_le C hC hne hV hk
  exact canBeMadeTriangleFree_of_cover hX hcard

/-! ## Equality -/

/-- The minimum in `tau` is attained. -/
theorem tau_spec {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) :
    ∃ X : Finset (Sym2 W), IsTriangleCover G X ∧ X.card = tau G := by
  have hne : {n | ∃ X, IsTriangleCover G X ∧ X.card = n}.Nonempty := by
    refine ⟨G.edgeFinset.card, G.edgeFinset, ⟨le_rfl, fun t ht => ?_⟩, rfl⟩
    obtain ⟨hcard, hadj⟩ := ht
    obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp (by rw [hcard]; decide)
    refine ⟨s(a, b), adj_edge_mem (hadj a ha b hb hab), fun v hv => ?_⟩
    rcases Sym2.mem_iff.mp hv with h | h
    · exact h ▸ ha
    · exact h ▸ hb
  obtain ⟨X, hX, hn⟩ := Nat.sInf_mem hne
  exact ⟨X, hX, hn⟩

/-- A core with an edge has a vertex, and the hub triangle over any core vertex is a triangle of the
book, so `nu (book C)` is positive. -/
theorem nu_book_pos (C : SimpleGraph V) (hne : C.edgeFinset.Nonempty) : 0 < nu (book C) := by
  obtain ⟨e, he⟩ := hne
  obtain ⟨x, -, -, -⟩ := exists_endpoints (G := C) he
  have hP : (book C).IsTrianglePacking ({hubTriT x} : Finset (Finset (V ⊕ Bool))) :=
    ⟨fun t ht => by rw [Finset.mem_singleton.mp ht]; exact isNClique_hubTriT C x,
      fun a ha _b hb hab => absurd (Finset.mem_singleton.mp ha)
        (fun h => hab (h.trans (Finset.mem_singleton.mp hb).symm))⟩
  have h := le_nu hP
  rw [Finset.card_singleton] at h
  exact h

/-- On two vertices, a graph with an edge is complete. -/
theorem complete_of_card_two {C : SimpleGraph V} (hV : Fintype.card V = 2)
    (hne : C.edgeFinset.Nonempty) : ∀ x y : V, x ≠ y → C.Adj x y := by
  obtain ⟨e, he⟩ := hne
  obtain ⟨x₀, y₀, rfl, hx₀y₀⟩ := exists_endpoints (G := C) he
  have hAdj : C.Adj x₀ y₀ :=
    (SimpleGraph.mem_edgeSet C).mp ((SimpleGraph.mem_edgeFinset (G := C)).mp he)
  intro x y hxy
  have huniv : ({x, y} : Finset V) = Finset.univ :=
    Finset.eq_univ_of_card _ (by
      rw [Finset.card_insert_of_notMem (a := x) (s := ({y} : Finset V)) (by simp [hxy]),
        Finset.card_singleton]
      exact hV.symm)
  have hx₀ : x₀ ∈ ({x, y} : Finset V) := by rw [huniv]; exact Finset.mem_univ _
  have hy₀ : y₀ ∈ ({x, y} : Finset V) := by rw [huniv]; exact Finset.mem_univ _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx₀ hy₀
  rcases hx₀ with h1 | h1 <;> rcases hy₀ with h2 | h2
  · exact absurd (h1.trans h2.symm) hx₀y₀
  · rw [h1, h2] at hAdj
    exact hAdj
  · rw [h1, h2] at hAdj
    exact SimpleGraph.Adj.symm hAdj
  · exact absurd (h1.trans h2.symm) hx₀y₀

/-- The book over a core on two vertices with an edge is complete. -/
theorem book_complete_of_card_two {C : SimpleGraph V} (hV : Fintype.card V = 2)
    (hne : C.edgeFinset.Nonempty) : ∀ a b : V ⊕ Bool, a ≠ b → (book C).Adj a b := by
  have hcomp := complete_of_card_two hV hne
  intro a b hab
  cases a with
  | inl x =>
      cases b with
      | inl y => exact (book_adj_core C).mpr (hcomp x y (fun h => hab (by rw [h])))
      | inr _i => simp [book, bookAdj]
  | inr i =>
      cases b with
      | inl _y => simp [book, bookAdj]
      | inr j => exact fun h => hab (congrArg Sum.inr h)

/-- Every three vertices of a complete graph form a triangle. -/
theorem isTriangle_erase_of_complete {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    (hcomp : ∀ a b : W, a ≠ b → G.Adj a b) (p : W) (hcard : Fintype.card W = 4) :
    IsTriangle G (Finset.univ.erase p) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
  · intro x _ y _ hxy
    exact hcomp x y hxy

/-- In a complete graph on four vertices any two triangles share at least two vertices. -/
theorem inter_card_two_of_complete {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    (hcard : Fintype.card W = 4) {t₁ t₂ : Finset W} (h₁ : IsTriangle G t₁) (h₂ : IsTriangle G t₂) :
    2 ≤ (t₁ ∩ t₂).card := by
  obtain ⟨hc₁, -⟩ := h₁
  obtain ⟨hc₂, -⟩ := h₂
  have hu := Finset.card_le_univ (s := t₁ ∪ t₂)
  rw [hcard] at hu
  have hi := Finset.card_inter_add_card_union (s := t₁) (t := t₂)
  omega

/-- A complete graph on four vertices has at most one triangle in any packing. -/
theorem nu_le_one_of_complete_four {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    (hcard : Fintype.card W = 4) : nu G ≤ 1 := by
  refine nu_le_of_forall (n := 1) fun T hT => Finset.card_le_one.mpr fun t₁ ht₁ t₂ ht₂ => ?_
  by_contra hne
  have h3 := hT.2 (Finset.mem_coe.mpr ht₁) (Finset.mem_coe.mpr ht₂) hne
  have h4 := inter_card_two_of_complete (G := G) hcard (isTriangle_of_isNClique (hT.1 t₁ ht₁))
    (isTriangle_of_isNClique (hT.1 t₂ ht₂))
  omega

/-- No set of at most one edge meets all triangles of a complete graph on four vertices. -/
theorem two_le_card_of_cover_complete_four {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} (hcomp : ∀ a b : W, a ≠ b → G.Adj a b) (hcard : Fintype.card W = 4)
    {X : Finset (Sym2 W)} (hX : IsTriangleCover G X) : 2 ≤ X.card := by
  by_contra hcon
  have hle : X.card ≤ 1 := by omega
  obtain ⟨p⟩ : Nonempty W := (Fintype.card_pos_iff).mp (by rw [hcard]; decide)
  obtain ⟨e₀, he₀, _⟩ := hX.2 _ (isTriangle_erase_of_complete hcomp p hcard)
  obtain ⟨q, p', heqp, _⟩ := exists_endpoints (hX.1 he₀)
  obtain ⟨e₁, he₁, hEt⟩ := hX.2 _ (isTriangle_erase_of_complete hcomp q hcard)
  have heq : e₁ = e₀ := Finset.card_le_one.mp hle e₁ he₁ e₀ he₀
  rw [heq, heqp] at hEt
  exact (Finset.mem_erase.mp (hEt q mem_l)).1 rfl

/-- The triangle cover number of a complete graph on four vertices is at least two. -/
theorem two_le_tau_of_complete_four {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    (hcomp : ∀ a b : W, a ≠ b → G.Adj a b) (hcard : Fintype.card W = 4) : 2 ≤ tau G := by
  obtain ⟨X, hX, hXc⟩ := tau_spec G
  rw [← hXc]
  exact two_le_card_of_cover_complete_four hcomp hcard hX

/-- **Equality.**  For a triangle-free core with an edge, `tau (book C) = 2 * nu (book C)` holds
exactly when the core has two vertices; the book is then the complete graph `K₄`. -/
theorem book_equality_iff_thm (C : SimpleGraph V) (hC : C.CliqueFree 3) (hne : C.edgeFinset.Nonempty) :
    tau (book C) = 2 * nu (book C) ↔ Fintype.card V = 2 := by
  constructor
  · intro h
    by_contra hV
    have hle := strict_book_lemma_thm C hC hne hV
    have hpos := nu_book_pos C hne
    omega
  · intro hV
    have hcomp := book_complete_of_card_two hV hne
    have hcard : Fintype.card (V ⊕ Bool) = 4 := by rw [Fintype.card_sum, hV]; simp
    have hnu : nu (book C) = 1 :=
      le_antisymm (nu_le_one_of_complete_four hcard) (nu_book_pos C hne)
    have htau : tau (book C) = 2 :=
      le_antisymm (le_trans (book_lemma_thm C hC hne) (by rw [hnu]))
        (two_le_tau_of_complete_four hcomp hcard)
    omega

end Book167

end
