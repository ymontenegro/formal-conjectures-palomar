/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mader.Partitions

/-!
# The descent

Induction on the number of edges plus the number of ordered pairs of vertices that are not terminals
in different classes. Gallai's theorem and the exchange step are hypotheses here.
-/

@[expose] public section

namespace SimpleGraph
universe u w
variable {V : Type u} {ι : Type w} {G : SimpleGraph V} {s : V → Option ι} {m : ℕ}

/-- Every admissible partition has value at least `m`. -/
def MinGe [Fintype V] (G : SimpleGraph V) (s : V → Option ι) (m : ℕ) : Prop :=
  ∀ U : V → ℕ, G.MaderPartition s U → m ≤ G.maderValue s U

/-! ### Changing the labels -/

/-- If terminals remain terminals and different classes remain different, the minimum does not
decrease. Every `S`-path is then a path for the new labels, because `SPath` allows terminals in the
interior. -/
theorem MinGe.relabel [Fintype V] {κ : Type*} {t : V → Option κ} (h : G.MinGe s m)
    (h1 : ∀ v, (s v).isSome → (t v).isSome)
    (h2 : ∀ v w, (s v).isSome → (s w).isSome → s v ≠ s w → t v ≠ t w) : G.MinGe t m := by
  intro U hU
  refine (h U fun P hP => hU ⟨P.a, P.b, P.walk, P.isPath, h1 _ P.ha, h1 _ P.hb,
    h2 _ _ P.ha P.hb P.ne⟩ hP).trans ?_
  refine Nat.add_le_add_left (Finset.sum_le_sum fun i _ => Nat.div_le_div_right ?_) _
  exact Set.ncard_le_ncard (fun v hv => ⟨hv.1, hv.2.imp_left (h1 v)⟩) (Set.toFinite _)

theorem splitLabel_isSome [DecidableEq V] {x : V} (hx : (s x).isSome) (v : V) :
    (splitLabel s x v).isSome ↔ (s v).isSome := by
  unfold splitLabel
  split_ifs with h
  · subst h; simp [hx]
  · simp

theorem splitLabel_ne [DecidableEq V] {x v w : V} (h : s v ≠ s w) :
    splitLabel s x v ≠ splitLabel s x w := by
  unfold splitLabel
  split_ifs with h1 h2 h2
  · exact absurd (h1 ▸ h2 ▸ rfl) h
  · cases s w <;> simp
  · cases s v <;> simp
  · exact fun e => h (Option.map_injective (Option.some_injective _) e)

/-! ### The measure -/

/-- The ordered pairs of vertices that are not terminals in different classes. -/
def badPairs (s : V → Option ι) : Set (V × V) :=
  {p | ¬ ((s p.1).isSome ∧ (s p.2).isSome ∧ s p.1 ≠ s p.2)}

noncomputable def maderMeasure (G : SimpleGraph V) (s : V → Option ι) : ℕ :=
  G.edgeSet.ncard + (badPairs s).ncard

theorem maderMeasure_relabel_lt [Finite V] {κ : Type*} {t : V → Option κ}
    (h1 : ∀ v, (s v).isSome → (t v).isSome)
    (h2 : ∀ v w, (s v).isSome → (s w).isSome → s v ≠ s w → t v ≠ t w)
    {x y : V} (hs : ¬ ((s x).isSome ∧ (s y).isSome ∧ s x ≠ s y))
    (ht : (t x).isSome ∧ (t y).isSome ∧ t x ≠ t y) : G.maderMeasure t < G.maderMeasure s := by
  refine Nat.add_lt_add_left (Set.ncard_lt_ncard ⟨?_, ?_⟩ (Set.toFinite _)) _
  · exact fun p hp h => hp ⟨h1 _ h.1, h1 _ h.2.1, h2 _ _ h.1 h.2.1 h.2.2⟩
  · exact fun h => (h (show (x, y) ∈ badPairs s from hs)) ht

/-! ### Deleting an edge inside a class -/

theorem exists_dart_iff {U : V → ℕ} {a b : V} (p : G.Walk a b) :
    (∃ d ∈ p.darts, U d.fst = U d.snd) ↔ ∃ v w, s(v, w) ∈ p.edges ∧ U v = U w := by
  constructor
  · rintro ⟨d, hd, e⟩
    exact ⟨d.fst, d.snd, List.mem_map.2 ⟨d, hd, rfl⟩, e⟩
  · rintro ⟨v, w, h, e⟩
    obtain ⟨d, hd, h⟩ := List.mem_map.1 h
    refine ⟨d, hd, ?_⟩
    rcases Sym2.eq_iff.1 (show s(d.fst, d.snd) = s(v, w) from h) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, e]
    · rw [h1, h2, e]

theorem MinGe.deleteEdge [Fintype V] (h : G.MinGe s m) {x y : V} (hxy : G.Adj x y)
    (hx : (s x).isSome) (e : s x = s y) : (G.deleteEdges {s(x, y)}).MinGe s m := by
  intro U hU
  have hy : (s y).isSome := e ▸ hx
  refine (h U (maderPartition_iff_strict.2 fun P hP h0 => ?_)).trans (le_of_eq ?_)
  · have hne : s(x, y) ∉ P.walk.edges := by
      intro he
      have h1 := hP x (P.walk.fst_mem_support_of_mem_edges he) hx
      have h2 := hP y (P.walk.snd_mem_support_of_mem_edges he) hy
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact hxy.ne (h1.trans h2.symm)
      · exact P.ne (h1 ▸ h2 ▸ e)
      · exact P.ne (h1 ▸ h2 ▸ e.symm)
      · exact hxy.ne (h1.trans h2.symm)
    have hE : ∀ f ∈ P.walk.edges, f ∈ (G.deleteEdges {s(x, y)}).edgeSet := by
      intro f hf
      rw [edgeSet_deleteEdges]
      exact ⟨P.walk.edges_subset_edgeSet hf, fun h => hne (Set.mem_singleton_iff.1 h ▸ hf)⟩
    have := hU ⟨P.a, P.b, P.walk.transfer _ hE, P.isPath.transfer hE, P.ha, P.hb, P.ne⟩
      (by simpa [Walk.support_transfer] using h0)
    rw [exists_dart_iff] at this ⊢
    simpa [Walk.edges_transfer] using this
  · have hB : ∀ i, G.maderB s U i = (G.deleteEdges {s(x, y)}).maderB s U i := by
      intro i
      ext v
      refine and_congr_right fun _ => ⟨?_, ?_⟩
      · rintro (h | ⟨w, hw, h⟩)
        · exact Or.inl h
        · by_cases hv : s(v, w) = s(x, y)
          · rcases Sym2.eq_iff.1 hv with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact Or.inl hx
            · exact Or.inl hy
          · exact Or.inr ⟨w, by simpa [deleteEdges_adj, hw] using hv, h⟩
      · rintro (h | ⟨w, hw, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨w, (deleteEdges_adj.1 hw).1, h⟩
    simp only [maderValue, hB]

theorem maderMeasure_deleteEdge_lt [Finite V] {x y : V} (hxy : G.Adj x y) :
    (G.deleteEdges {s(x, y)}).maderMeasure s < G.maderMeasure s := by
  refine Nat.add_lt_add_right (Set.ncard_lt_ncard ?_ (Set.toFinite _)) _
  rw [edgeSet_deleteEdges]
  exact Set.sdiff_singleton_ssubset.2 hxy

/-! ### Classes with one vertex -/

theorem exists_packing_of_gallai [Fintype V] (hG : GallaiStatement G) (h : G.MinGe s m)
    (hinj : ∀ v w, (s v).isSome → s v = s w → v = w) :
    ∃ P : Fin m → G.SPath s, IsPacking P := by
  classical
  set T : Set V := {v | (s v).isSome} with hT
  suffices hW : ∀ W, m ≤ G.gallaiValue T W by
    obtain ⟨P, hP⟩ := hG T m hW
    have ht : ∀ {v}, (singletonLabel T v).isSome → (s v).isSome := by
      intro v hv
      by_contra h
      simp [singletonLabel, hT, h] at hv
    refine ⟨fun j => ⟨(P j).a, (P j).b, (P j).walk, (P j).isPath, ht (P j).ha, ht (P j).hb,
      fun e => (P j).ne (congrArg _ (hinj _ _ (ht (P j).ha) e))⟩, hP⟩
  · intro W
    have := Fintype.ofFinite (G.induce Wᶜ).ConnectedComponent
    obtain ⟨c, hc⟩ := exists_injective_nat (G.induce Wᶜ).ConnectedComponent
    let U : V → ℕ := fun v =>
      if h : v ∈ Wᶜ then c ((G.induce Wᶜ).connectedComponentMk ⟨v, h⟩) + 1 else 0
    have hU0 : ∀ v, U v = 0 ↔ v ∈ W := by
      intro v
      by_cases h : v ∈ W <;> simp [U, h]
    have hadj : ∀ v w, G.Adj v w → U v ≠ 0 → U w ≠ 0 → U v = U w := by
      intro v w hvw hv hw
      have hv' : v ∈ Wᶜ := fun h => hv ((hU0 v).2 h)
      have hw' : w ∈ Wᶜ := fun h => hw ((hU0 w).2 h)
      have : (G.induce Wᶜ).connectedComponentMk ⟨v, hv'⟩ =
          (G.induce Wᶜ).connectedComponentMk ⟨w, hw'⟩ :=
        ConnectedComponent.sound (Adj.reachable (by simpa using hvw))
      simp only [U, dite_eq_left hv', dite_eq_left hw', this]
    refine (h U fun P h0 => ?_).trans ?_
    · obtain ⟨a, b, p, hp, ha, hb, hne⟩ := P
      cases p with
      | nil => exact absurd rfl hne
      | @cons _ z _ haz p =>
        exact ⟨⟨(a, z), haz⟩, by simp, hadj a z haz (h0 a (by simp)) (h0 z (by simp))⟩
    · have hW : {v | U v = 0} = W := Set.ext hU0
      rw [maderValue, gallaiValue, hW, finsum_eq_sum_of_fintype]
      refine Nat.add_le_add_left ?_ _
      have hsub : (Finset.univ.image U).erase 0 ⊆
          Finset.univ.image fun K : (G.induce Wᶜ).ConnectedComponent => c K + 1 := by
        intro i hi
        obtain ⟨hi0, hi⟩ := Finset.mem_erase.1 hi
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hi
        have hv' : v ∈ Wᶜ := fun h => hi0 ((hU0 v).2 h)
        exact Finset.mem_image.2 ⟨(G.induce Wᶜ).connectedComponentMk ⟨v, hv'⟩, Finset.mem_univ _,
          by simp only [U, dite_eq_left hv']⟩
      refine (Finset.sum_le_sum_of_subset hsub).trans ?_
      rw [Finset.sum_image fun a _ b _ h => hc (Nat.succ_injective h)]
      refine Finset.sum_le_sum fun K _ => Nat.div_le_div_right
        (Set.ncard_le_ncard ?_ (Set.toFinite _))
      rintro v ⟨hv, hB⟩
      have hv0 : U v ≠ 0 := by omega
      have hv' : v ∈ Wᶜ := fun h => hv0 ((hU0 v).2 h)
      refine ⟨⟨⟨v, hv'⟩, ?_, rfl⟩, ?_⟩
      · simp only [U, dite_eq_left hv'] at hv
        exact hc (Nat.succ_injective hv)
      · rcases hB with h | ⟨w, hw, hw0, hwi⟩
        · exact h
        · exact absurd ((hadj v w hw hv0 hw0).symm.trans hv) hwi

/-! ### The induction -/

/-- The step for a class with at least two vertices, when no edge joins two vertices of a class. -/
theorem exists_packing_step [Fintype V] [DecidableEq V] (hE : ExchangeStatement G s)
    (hstable : ∀ v w, G.Adj v w → (s v).isSome → s v ≠ s w)
    {x : V} {i : ι} (hx : s x = some i)
    (hP : ∃ P : Fin m → G.SPath (splitLabel s x), IsPacking P)
    (hQ : ∀ u, s u = none → ∃ Q : Fin m → G.SPath (addLabel s u i), IsPacking Q) :
    ∃ P : Fin m → G.SPath s, IsPacking P := by
  have hxs : (s x).isSome := by simp [hx]
  obtain ⟨P₀, hP₀⟩ := hP
  obtain ⟨P, hP, hstr, -⟩ := hP₀.exists_strict
  have hsome : ∀ {v}, (splitLabel s x v).isSome → (s v).isSome :=
    fun {v} => (splitLabel_isSome hxs v).1
  by_cases hall : ∀ j, s (P j).a ≠ s (P j).b
  · exact ⟨fun j => ⟨(P j).a, (P j).b, (P j).walk, (P j).isPath, hsome (P j).ha,
      hsome (P j).hb, hall j⟩, hP⟩
  push Not at hall
  obtain ⟨j, hj⟩ := hall
  -- one end is `x` and the other is in its class
  have hends : ∃ z, x ≠ z ∧ s z = some i ∧
      ((P j).a = x ∧ (P j).b = z ∨ (P j).a = z ∧ (P j).b = x) := by
    by_cases h1 : (P j).a = x
    · exact ⟨(P j).b, fun h => (P j).ne (by rw [h1, ← h]), by rw [← hj, h1, hx], Or.inl ⟨h1, rfl⟩⟩
    · by_cases h2 : (P j).b = x
      · exact ⟨(P j).a, fun h => h1 h.symm, by rw [hj, h2, hx], Or.inr ⟨rfl, h2⟩⟩
      · exact absurd (by simp [splitLabel, h1, h2, hj]) (P j).ne
  obtain ⟨z, hxz, hz, hab⟩ := hends
  -- there is an interior vertex, because no edge joins two vertices of a class
  have hu : ∃ u ∈ (P j).walk.support, s u = none := by
    have hst := hstr j
    have hne := (P j).ne
    have ha := hsome (P j).ha
    have hpath := (P j).isPath
    unfold SPath.Strict at hst
    generalize (P j).walk = p at hst hpath
    generalize (P j).a = a at *
    generalize (P j).b = b at *
    cases p with
    | nil => exact absurd rfl hne
    | @cons _ c _ hac p =>
      refine ⟨c, by simp, ?_⟩
      by_contra hc
      have hc' : (s c).isSome := Option.isSome_iff_ne_none.2 hc
      rcases hst c (by simp) ((splitLabel_isSome hxs c).2 hc') with h | h
      · exact hac.ne h.symm
      · exact hstable a c hac ha (h ▸ hj)
  obtain ⟨u, hu, hun⟩ := hu
  exact hE m x z u i hxz hx hz hun P hP hstr j hab hu (hQ u hun)

theorem exists_packing_of_minGe [Fintype V]
    (hG : ∀ (κ : Type w) (G : SimpleGraph V) (s : V → Option κ), G.MinGe s m →
      (∀ v w, (s v).isSome → s v = s w → v = w) → ∃ P : Fin m → G.SPath s, IsPacking P)
    (hE : ∀ [DecidableEq V] (κ : Type w) (G : SimpleGraph V) (s : V → Option κ),
      ExchangeStatement G s)
    (h : G.MinGe s m) : ∃ P : Fin m → G.SPath s, IsPacking P := by
  classical
  induction hn : G.maderMeasure s using Nat.strong_induction_on generalizing ι G with
  | _ n ih =>
    subst hn
    by_cases hstable : ∀ v w, G.Adj v w → (s v).isSome → s v ≠ s w
    swap
    · push Not at hstable
      obtain ⟨x, y, hxy, hx, e⟩ := hstable
      obtain ⟨P, hP⟩ := ih _ (maderMeasure_deleteEdge_lt hxy) (h.deleteEdge hxy hx e) rfl
      refine ⟨fun j => ⟨(P j).a, (P j).b, (P j).walk.mapLe (deleteEdges_le _),
        (P j).isPath.mapLe _, (P j).ha, (P j).hb, (P j).ne⟩, fun i j hij => ?_⟩
      simpa [Walk.support_mapLe_eq_support] using hP i j hij
    by_cases hinj : ∀ v w, (s v).isSome → s v = s w → v = w
    · exact hG ι G s h hinj
    push Not at hinj
    obtain ⟨x, y, hxs, hxy', hxy⟩ := hinj
    obtain ⟨i, hx⟩ := Option.isSome_iff_exists.1 hxs
    have hy : s y = some i := hxy' ▸ hx
    by_cases hone : ∀ v w, (s v).isSome → (s w).isSome → s v = s w
    · obtain ⟨U, hU, h0⟩ := exists_maderValue_eq_zero (G := G) (isEmpty_sPath_of_one_class hone)
      obtain rfl : m = 0 := Nat.le_zero.1 (h0 ▸ h U hU)
      exact ⟨fun j => j.elim0, fun j => j.elim0⟩
    -- a terminal in a class other than `i`
    obtain ⟨z, hz, hzi⟩ : ∃ z, (s z).isSome ∧ s z ≠ some i := by
      by_contra hcon
      push Not at hcon
      exact hone fun v w hv hw => (hcon v hv).trans (hcon w hw).symm
    refine exists_packing_step (hE ι G s) hstable hx ?_ fun u hu => ?_
    · have h1 : ∀ v, (s v).isSome → (splitLabel s x v).isSome :=
        fun v => (splitLabel_isSome hxs v).2
      have h2 : ∀ v w, (s v).isSome → (s w).isSome → s v ≠ s w →
          splitLabel s x v ≠ splitLabel s x w := fun _ _ _ _ => splitLabel_ne
      refine ih _ (maderMeasure_relabel_lt h1 h2 (x := x) (y := y) (fun h => h.2.2 hxy')
        ⟨h1 _ hxs, h1 _ (hxy' ▸ hxs), ?_⟩) (h.relabel h1 h2) rfl
      simp [splitLabel, hxy.symm, hy]
    · have hne : ∀ {v}, (s v).isSome → v ≠ u := by
        rintro v hv rfl
        simp [hu] at hv
      have hval : ∀ {v}, (s v).isSome → addLabel s u i v = s v :=
        fun hv => Function.update_of_ne (hne hv) _ _
      have h1 : ∀ v, (s v).isSome → (addLabel s u i v).isSome := fun v hv => by rwa [hval hv]
      have h2 : ∀ v w, (s v).isSome → (s w).isSome → s v ≠ s w →
          addLabel s u i v ≠ addLabel s u i w := fun v w hv hw h => by rwa [hval hv, hval hw]
      refine ih _ (maderMeasure_relabel_lt h1 h2 (x := u) (y := z) (by simp [hu])
        ⟨by simp [addLabel], h1 _ hz, ?_⟩) (h.relabel h1 h2) rfl
      rw [hval hz]
      simpa [addLabel] using hzi.symm

end SimpleGraph
