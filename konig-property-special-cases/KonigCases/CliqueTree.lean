/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import KonigCases.Simplicial

/-!
# A tree order on the maximal cliques

In a chordal graph whose vertices lie in finitely many maximal cliques, the sets of vertices carry a
tree order for which the maximal cliques through each vertex form a subtree. The tree is an order
and not a graph, so that the conditions concern pairs and the change of root is explicit.
-/

@[expose] public section

universe u v

namespace KonigSpecialCases

section tree
variable {T : Type v}

/-- A partial order in which the elements below any given one form a chain. -/
def IsTreeOrder (r : T → T → Prop) : Prop :=
  (∀ x, r x x) ∧ (∀ x y z, r x y → r y z → r x z) ∧ (∀ x y, r x y → r y x → x = y) ∧
    ∀ x y z, r x z → r y z → r x y ∨ r y x

/-- `F` has a least element and is convex above it. -/
def IsSubtree (r : T → T → Prop) (F : Set T) : Prop :=
  ∃ t ∈ F, ∀ z ∈ F, r t z ∧ ∀ x, r t x → r x z → x ∈ F

/-- Change of root: `ρ x` is the new root of the part of `x`. -/
def Reroot (r : T → T → Prop) (ρ : T → T) (x y : T) : Prop :=
  (r x y ∨ r x (ρ y)) ∧ ∀ u, r u y → r u (ρ y) → r u x

variable {r : T → T → Prop} {ρ : T → T}

theorem reroot_root (h : IsTreeOrder r) (y : T) : Reroot r ρ (ρ y) y :=
    ⟨Or.inr (h.1 _), fun _ _ q => q⟩

theorem reroot_const (hρ : ∀ x y, r x y → ρ x = ρ y) (hρ2 : ∀ x, ρ (ρ x) = ρ x) {x y : T}
    (h : Reroot r ρ x y) : ρ x = ρ y := by
  rcases h.1 with q | q
  · exact hρ _ _ q
  · rw [hρ _ _ q, hρ2]

theorem reroot_treeOrder (h : IsTreeOrder r) (hρ : ∀ x y, r x y → ρ x = ρ y)
    (hρ2 : ∀ x, ρ (ρ x) = ρ x) :
    IsTreeOrder (Reroot r ρ) := by
  obtain ⟨hr, ht, ha, hl⟩ := h
  refine ⟨fun x => ⟨Or.inl (hr x), fun u q _ => q⟩, ?_, ?_, ?_⟩
  · intro x y z hxy hyz
    have e := reroot_const hρ hρ2 hyz
    obtain ⟨h1, h2⟩ := hxy
    obtain ⟨h3, h4⟩ := hyz
    rw [e] at h1 h2
    refine ⟨?_, fun u q1 q2 => h2 u (h4 u q1 q2) q2⟩
    rcases h1 with q | q
    · rcases h3 with s | s
      · exact Or.inl (ht _ _ _ q s)
      · exact Or.inr (ht _ _ _ q s)
    · exact Or.inr q
  · intro x y hxy hyx
    have e := reroot_const hρ hρ2 hxy
    obtain ⟨h1, h2⟩ := hxy
    obtain ⟨h3, h4⟩ := hyx
    rw [e] at h3 h4
    rcases h1 with q | q
    · rcases h3 with s | s
      · exact ha _ _ q s
      · exact ha _ _ q (h2 y (hr y) s)
    · rcases h3 with s | s
      · exact ha _ _ (h4 x (hr x) q) s
      · exact ha _ _ (h4 x (hr x) q) (h2 y (hr y) s)
  · intro x y z hx hy
    have e1 := reroot_const hρ hρ2 hx
    have e2 := reroot_const hρ hρ2 hy
    obtain ⟨h1, h2⟩ := hx
    obtain ⟨h3, h4⟩ := hy
    show (_ ∧ _) ∨ (_ ∧ _)
    rw [e1, e2]
    rcases h1 with q | q <;> rcases h3 with s | s
    · rcases hl x y z q s with w | w
      · exact Or.inl ⟨Or.inl w, fun u a b => h2 u (ht _ _ _ a s) b⟩
      · exact Or.inr ⟨Or.inl w, fun u a b => h4 u (ht _ _ _ a q) b⟩
    · exact Or.inr ⟨Or.inr s, fun u a b => h4 u (ht _ _ _ a q) b⟩
    · exact Or.inl ⟨Or.inr q, fun u a b => h2 u (ht _ _ _ a s) b⟩
    · rcases hl x y _ q s with w | w
      · exact Or.inr ⟨Or.inr s, fun u a _ => ht _ _ _ a w⟩
      · exact Or.inl ⟨Or.inr q, fun u a _ => ht _ _ _ a w⟩

/-- A nonempty finite chain has a greatest element. -/
theorem exists_greatest (h : IsTreeOrder r) {S : Set T} (hS : S.Finite) (hne : S.Nonempty)
    (hc : ∀ x ∈ S, ∀ y ∈ S, r x y ∨ r y x) : ∃ m ∈ S, ∀ x ∈ S, r x m := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact absurd hne Set.not_nonempty_empty
  | @insert a S _ _ ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨a, by simp, by simpa using h.1 a⟩
    · obtain ⟨m, hm, hmx⟩ := ih hS fun x hx y hy =>
        hc x (Set.mem_insert_of_mem a hx) y (Set.mem_insert_of_mem a hy)
      rcases hc a (Set.mem_insert a S) m (Set.mem_insert_of_mem a hm) with q | q
      · refine ⟨m, Set.mem_insert_of_mem a hm, fun x hx => ?_⟩
        rcases hx with rfl | hx
        · exact q
        · exact hmx x hx
      · refine ⟨a, Set.mem_insert a S, fun x hx => ?_⟩
        rcases hx with rfl | hx
        · exact h.1 x
        · exact h.2.1 _ _ _ (hmx x hx) q

theorem reroot_subtree (h : IsTreeOrder r) (hρ : ∀ x y, r x y → ρ x = ρ y)
    (hρ2 : ∀ x, ρ (ρ x) = ρ x)
    {F : Set T} (hF : F.Finite) (hb : IsSubtree r F) : IsSubtree (Reroot r ρ) F := by
  obtain ⟨hr, ht, ha, hl⟩ := id h
  obtain ⟨t, htF, htz⟩ := hb
  have e : ∀ z ∈ F, ρ z = ρ t := fun z hz => (hρ _ _ (htz z hz).1).symm
  by_cases hto : r t (ρ t)
  · obtain ⟨m, ⟨hmF, hmρ⟩, hm⟩ := exists_greatest h (S := {x | x ∈ F ∧ r x (ρ t)})
      (hF.subset fun x hx => hx.1) ⟨t, htF, hto⟩ (fun x hx y hy => hl x y _ hx.2 hy.2)
    refine ⟨m, hmF, fun z hz => ⟨⟨Or.inr (by rw [e z hz]; exact hmρ), fun u h1 h2 => ?_⟩, ?_⟩⟩
    · rw [e z hz] at h2
      rcases hl u m _ h2 hmρ with q | q
      · exact q
      · exact hm u ⟨(htz z hz).2 u (ht _ _ _ (htz m hmF).1 q) h1, h2⟩
    · intro x hmx hxz
      have ex := reroot_const hρ hρ2 hxz
      have htx : r t x := hxz.2 t (htz z hz).1 (by rw [e z hz]; exact hto)
      rcases hxz.1 with q | q
      · exact (htz z hz).2 x htx q
      · exact (htz m hmF).2 x htx (hmx.2 x (hr x) (by rw [ex]; exact q))
  · refine ⟨t, htF, fun z hz => ⟨⟨Or.inl (htz z hz).1, fun u h1 h2 => ?_⟩, ?_⟩⟩
    · rw [e z hz] at h2
      rcases hl u t z h1 (htz z hz).1 with q | q
      · exact q
      · exact absurd (ht _ _ _ q h2) hto
    · intro x htx hxz
      have ex := (reroot_const hρ hρ2 hxz).trans (e z hz)
      have htx' : r t x := by
        rcases htx.1 with q | q
        · exact q
        · exact absurd (ex ▸ q) hto
      rcases hxz.1 with q | q
      · exact (htz z hz).2 x htx' q
      · exact absurd (ht _ _ _ htx' (e z hz ▸ q)) hto

/-- The elements of `S` become leaves attached to the root `L`. -/
def Hang (R : T → T → Prop) (L : T) (S : Set T) (x y : T) : Prop :=
  x = y ∨ x = L ∨ (x ∉ S ∧ y ∉ S ∧ R x y)

theorem hang_treeOrder {R : T → T → Prop} (h : IsTreeOrder R) {L : T} (hL : ∀ x, R L x)
    (S : Set T) :
    IsTreeOrder (Hang R L S) := by
  obtain ⟨hr, ht, ha, hl⟩ := h
  refine ⟨fun x => Or.inl rfl, ?_, ?_, ?_⟩
  · rintro x y z (rfl | rfl | ⟨h1, h2, h3⟩) hyz
    · exact hyz
    · exact Or.inr (Or.inl rfl)
    · rcases hyz with rfl | rfl | ⟨h4, h5, h6⟩
      · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
      · exact Or.inr (Or.inl (ha _ _ h3 (hL x)))
      · exact Or.inr (Or.inr ⟨h1, h5, ht _ _ _ h3 h6⟩)
  · rintro x y (rfl | rfl | ⟨h1, h2, h3⟩) hyx
    · rfl
    · rcases hyx with q | q | ⟨-, -, q⟩
      · exact q.symm
      · exact q.symm
      · exact ha _ _ (hL y) q
    · rcases hyx with q | rfl | ⟨-, -, q⟩
      · exact q.symm
      · exact ha _ _ h3 (hL x)
      · exact ha _ _ h3 q
  · rintro x y z (rfl | rfl | ⟨h1, h2, h3⟩) hy
    · exact Or.inr hy
    · exact Or.inl (Or.inr (Or.inl rfl))
    · rcases hy with rfl | rfl | ⟨h4, h5, h6⟩
      · exact Or.inl (Or.inr (Or.inr ⟨h1, h2, h3⟩))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · rcases hl _ _ _ h3 h6 with q | q
        · exact Or.inl (Or.inr (Or.inr ⟨h1, h4, q⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h4, h1, q⟩))

theorem hang_subtree {R : T → T → Prop} (h : IsTreeOrder R) {L : T} (hL : ∀ x, R L x) {S F : Set T}
    (hb : IsSubtree R F) (hSF : ∀ z ∈ F, z ∈ S → L ∈ F) : IsSubtree (Hang R L S) F := by
  obtain ⟨hr, ht, ha, hl⟩ := h
  obtain ⟨t, htF, htz⟩ := hb
  by_cases hLF : L ∈ F
  · have : t = L := ha _ _ (htz L hLF).1 (hL t)
    subst this
    refine ⟨t, htF, fun z hz => ⟨Or.inr (Or.inl rfl), fun x _ hxz => ?_⟩⟩
    rcases hxz with rfl | rfl | ⟨-, -, q⟩
    · exact hz
    · exact htF
    · exact (htz z hz).2 x (hL x) q
  · have hS : ∀ z ∈ F, z ∉ S := fun z hz q => hLF (hSF z hz q)
    refine ⟨t, htF, fun z hz => ⟨Or.inr (Or.inr ⟨hS t htF, hS z hz, (htz z hz).1⟩), ?_⟩⟩
    intro x htx hxz
    have htx' : R t x := by
      rcases htx with rfl | rfl | ⟨-, -, q⟩
      · exact hr _
      · exact hL x
      · exact q
    rcases hxz with rfl | rfl | ⟨-, -, q⟩
    · exact hz
    · exact absurd (ha _ _ htx' (hL t) ▸ htF) hLF
    · exact (htz z hz).2 x htx' q

/-- The star with centre `L`. -/
theorem hang_star {R : T → T → Prop} (h : IsTreeOrder R) {L : T} (hL : ∀ x, R L x) {S F : Set T}
    (hLF : L ∈ F) (hFS : ∀ z ∈ F, z ≠ L → z ∈ S) : IsSubtree (Hang R L S) F := by
  refine ⟨L, hLF, fun z hz => ⟨Or.inr (Or.inl rfl), fun x _ hxz => ?_⟩⟩
  rcases hxz with rfl | rfl | ⟨-, h2, q⟩
  · exact hz
  · exact hLF
  · by_cases e : z = L
    · subst e
      exact h.2.2.1 _ _ q (hL x) ▸ hLF
    · exact absurd (hFS z hz e) h2

end tree

variable {V : Type u} {G : SimpleGraph V}

/-- The maximal cliques that contain `v`. -/
def maxCliques (G : SimpleGraph V) (v : V) : Set (Set V) :=
    {K | Maximal (fun S => G.IsClique S) K ∧ v ∈ K}

theorem exists_maxClique {S : Set V} (hS : G.IsClique S) :
    ∃ K, Maximal (fun S => G.IsClique S) K ∧ S ⊆ K := by
  have conv : ∀ S : Set V, IsChain G.Adj S ↔ G.IsClique S := fun S =>
    ⟨fun h a ha b hb hab => (h ha hb hab).elim id fun q => q.symm,
      fun h a ha b hb hab => Or.inl (h ha hb hab)⟩
  obtain ⟨K, hK, hSK⟩ := ((conv S).2 hS).exists_maxChain
  exact ⟨K, ⟨(conv K).1 hK.1, fun L hL hKL => (hK.2 ((conv L).2 hL) hKL).ge⟩, hSK⟩

/-- The tree order for finitely many vertices, by removing a simplicial vertex. -/
theorem cliqueTree_finite (hG : IsChordal G) (h : ∀ v, (maxCliques G v).Finite) (W : Finset V) :
    ∃ r : Set V → Set V → Prop, IsTreeOrder r ∧ ∀ v ∈ W, IsSubtree r (maxCliques G v) := by
  classical
  induction W using Finset.strongInduction with
  | H W ih =>
  rcases W.eq_empty_or_nonempty with rfl | hne
  · exact ⟨Eq, ⟨fun _ => rfl, fun _ _ _ a b => a.trans b, fun _ _ a _ => a,
      fun _ _ _ a b => Or.inl (a.trans b.symm)⟩, by simp⟩
  obtain ⟨s, hs, hsi⟩ := (exists_simplicial hG W).1 hne
  obtain ⟨r, hr, hrb⟩ := ih (W.erase s) (Finset.erase_ssubset hs)
  obtain ⟨L, hLm, hLs⟩ := exists_maxClique (G := G) (S := insert s {a | a ∈ W ∧ G.Adj s a}) (by
    intro a ha b hb hab
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact hb.2
    · exact ha.2.symm
    · exact hsi a ha.1 b hb.1 ha.2 hb.2 hab)
  have hsL : s ∈ L := hLs (Set.mem_insert _ _)
  have hR : IsTreeOrder (Reroot r fun _ => L) := reroot_treeOrder hr (fun _ _ _ => rfl) fun _ => rfl
  have hRL : ∀ x, Reroot r (fun _ => L) L x := fun x => reroot_root (ρ := fun _ => L) hr x
  refine ⟨Hang (Reroot r fun _ => L) L {K | K ∈ maxCliques G s ∧ K ≠ L}, hang_treeOrder hR hRL _,
    fun v hv => ?_⟩
  by_cases hvs : v = s
  · subst hvs
    exact hang_star hR hRL ⟨hLm, hsL⟩ fun z hz hzL => ⟨hz, hzL⟩
  · refine hang_subtree hR hRL (reroot_subtree (ρ := fun _ => L) hr (fun _ _ _ => rfl)
      (fun _ => rfl) (h v)
      (hrb v (Finset.mem_erase.2 ⟨hvs, hv⟩))) fun K hK hKS => ⟨hLm, hLs ?_⟩
    exact Set.mem_insert_of_mem _ ⟨hv, hK.1.prop hKS.1.2 hK.2 (Ne.symm hvs)⟩

/-- The tree order for all vertices, by compactness. -/
theorem cliqueTree (hG : IsChordal G) (h : ∀ v, (maxCliques G v).Finite) :
    ∃ r : Set V → Set V → Prop, IsTreeOrder r ∧ ∀ v, IsSubtree r (maxCliques G v) := by
  classical
  choose r hr hrb using cliqueTree_finite hG h
  obtain ⟨χ, hχ⟩ := Finset.rado_selection (α := (Set V × Set V) ⊕ V) (β := fun _ => Bool)
    fun t => Sum.elim (fun p => decide (r t.toRight p.1 p.2)) fun _ => true
  let R : Set V → Set V → Prop := fun x y => χ (.inl (x, y)) = true
  have key : ∀ s : Finset ((Set V × Set V) ⊕ V), ∃ t : Finset ((Set V × Set V) ⊕ V), s ⊆ t ∧
      ∀ x y, .inl (x, y) ∈ s → (R x y ↔ r t.toRight x y) := by
    intro s
    obtain ⟨t, hst, ht⟩ := hχ s
    refine ⟨t, hst, fun x y hxy => ?_⟩
    show χ (.inl (x, y)) = true ↔ _
    rw [ht _ hxy]
    simp
  refine ⟨R, ⟨fun x => ?_, fun x y z a b => ?_, fun x y a b => ?_, fun x y z a b => ?_⟩,
      fun v => ?_⟩
  · obtain ⟨t, -, ht⟩ := key {.inl (x, x)}
    exact (ht x x (by simp)).2 ((hr _).1 x)
  · obtain ⟨t, -, ht⟩ := key {.inl (x, y), .inl (y, z), .inl (x, z)}
    exact (ht x z (by simp)).2 ((hr _).2.1 x y z ((ht x y (by simp)).1 a) ((ht y z (by simp)).1 b))
  · obtain ⟨t, -, ht⟩ := key {.inl (x, y), .inl (y, x)}
    exact (hr _).2.2.1 x y ((ht x y (by simp)).1 a) ((ht y x (by simp)).1 b)
  · obtain ⟨t, -, ht⟩ := key {.inl (x, z), .inl (y, z), .inl (x, y), .inl (y, x)}
    exact ((hr _).2.2.2 x y z ((ht x z (by simp)).1 a) ((ht y z (by simp)).1 b)).imp
      (ht x y (by simp)).2 (ht y x (by simp)).2
  · let s₀ : Finset ((Set V × Set V) ⊕ V) :=
      insert (.inr v) (((h v).toFinset ×ˢ (h v).toFinset).image .inl)
    have hs₀ : ∀ x ∈ maxCliques G v, ∀ y ∈ maxCliques G v,
        (.inl (x, y) : (Set V × Set V) ⊕ V) ∈ s₀ := by
      intro x hx y hy
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (Finset.mem_product.2 ⟨(h v).mem_toFinset.2 hx, (h v).mem_toFinset.2 hy⟩))
    have hv₀ : ∀ t : Finset ((Set V × Set V) ⊕ V), s₀ ⊆ t → v ∈ t.toRight := fun t ht =>
      Finset.mem_toRight.2 (ht (Finset.mem_insert_self _ _))
    obtain ⟨t, hst, ht⟩ := key s₀
    obtain ⟨a, ha, haz⟩ := hrb t.toRight v (hv₀ t hst)
    refine ⟨a, ha, fun z hz => ⟨(ht a z (hs₀ a ha z hz)).2 (haz z hz).1, fun x hax hxz => ?_⟩⟩
    obtain ⟨t', hst', ht'⟩ := key (insert (.inl (a, x)) (insert (.inl (x, z)) s₀))
    have hs' : s₀ ⊆ insert (.inl (a, x)) (insert (.inl (x, z)) s₀) :=
      (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
    obtain ⟨b, hb, hbz⟩ := hrb t'.toRight v (hv₀ t' (hs'.trans hst'))
    have hab : a = b := (hr _).2.2.1 a b
      ((ht' a b (hs' (hs₀ a ha b hb))).1 ((ht a b (hs₀ a ha b hb)).2 (haz b hb).1)) (hbz a ha).1
    subst hab
    exact (hbz z hz).2 x ((ht' a x (by simp)).1 hax) ((ht' x z (by simp)).1 hxz)

end KonigSpecialCases
