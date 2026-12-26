/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mader.Duplication
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Gallai's theorem on disjoint `T`-paths

The matching of `exists_dup_matching` is projected to a subgraph `H` of `G`. The notes of Schrijver
follow alternating paths in the union of this matching and the matching that joins the two copies of
each vertex outside `T`. Here we count the matched copies over each component of `H`: at least `m`
components contain two vertices of `T`, and each of them contains a path between two such vertices.
-/

@[expose] public section

namespace SimpleGraph
open Finset

variable {V : Type*}

/-- The projection to `V` of a matching of the duplicated graph. -/
def dupMap {G : SimpleGraph V} {T : Set V} (M : (dup G T).Subgraph) : SimpleGraph V where
  Adj v w := v ≠ w ∧ ∃ x y, dupProj T x = v ∧ dupProj T y = w ∧ M.Adj x y
  symm := ⟨fun _ _ ⟨h, x, y, hx, hy, hM⟩ => ⟨h.symm, y, x, hy, hx, hM.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma dupMap_le {G : SimpleGraph V} {T : Set V} (M : (dup G T).Subgraph) : dupMap M ≤ G := by
  rintro _ _ ⟨h, x, y, rfl, rfl, hM⟩
  exact (M.adj_sub hM).2.resolve_left h

/-- A matching covers an even number of vertices of a set closed under its edges. -/
private lemma even_verts_inter {W : Type*} [Finite W] {G : SimpleGraph W} {M : G.Subgraph}
    (hM : M.IsMatching) (S : Set W) (hS : ∀ x y, M.Adj x y → x ∈ S → y ∈ S) :
    Even (M.verts ∩ S).ncard := by
  classical
  have := Fintype.ofFinite W
  have h : (M.induce (M.verts ∩ S)).IsMatching := by
    rintro x ⟨hx, hxS⟩
    obtain ⟨y, hy, hu⟩ := hM hx
    refine ⟨y, ⟨⟨hx, hxS⟩, ⟨M.edge_vert hy.symm, hS _ _ hy hxS⟩, hy⟩, fun z hz => hu z hz.2.2⟩
  have := h.even_card
  rwa [← Set.ncard_eq_toFinset_card'] at this

open Classical in
/-- At least `m` components of the projection contain two terminals. -/
lemma le_card_good_components [Fintype V] {G : SimpleGraph V} {T : Set V} {m : ℕ}
    {M : (dup G T).Subgraph} (hM : M.IsMatching)
    (hm : 2 * m + 2 * (Tᶜ).ncard ≤ M.verts.ncard) :
    m ≤ #{K : (dupMap M).ConnectedComponent | 2 ≤ #{v | v ∈ K.supp ∧ v ∈ T}} := by
  set H := dupMap M
  -- number of matched copies of `v`
  let μ : V → ℕ := fun v => #{x | dupProj T x = v ∧ x ∈ M.verts}
  have hμ : ∀ v, μ v ≤ if v ∈ T then 1 else 2 := by
    intro v
    simp only [μ, Finset.card_filter]
    rw [sum_dupVert, Finset.sum_eq_single v]
    · by_cases hT : v ∈ T
      · simp only [hT, not_true_eq_false, dite_false, ite_true]
        split_ifs <;> simp
      · simp only [hT, not_false_eq_true, dite_true, ite_false]
        split_ifs <;> simp
    · intro w _ hw
      simp [hw]
    · simp
  have hdeg : ∀ (K : H.ConnectedComponent) (v : K), K.toSimpleGraph.degree v ≤ μ v := by
    intro K v
    have hex : ∀ w ∈ K.toSimpleGraph.neighborFinset v,
        ∃ x y, dupProj T x = v ∧ dupProj T y = w ∧ M.Adj x y := by
      intro w hw
      rw [mem_neighborFinset] at hw
      exact (show H.Adj v w from hw).2
    have : Nonempty (DupVert T) := ⟨.inl v⟩
    choose! f g hf hg hfg using hex
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro w hw
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨hf w hw, M.edge_vert (hfg w hw)⟩
    · intro w hw w' hw' he
      have h1 := hfg w hw
      rw [he] at h1
      have h2 := hM.eq_of_adj_left h1 (hfg w' hw')
      exact Subtype.ext ((hg w hw).symm.trans ((congrArg _ h2).trans (hg w' hw')))
  let P : H.ConnectedComponent → ℕ := fun K => ∑ v ∈ univ.filter (· ∈ K.supp), μ v
  let t : H.ConnectedComponent → ℕ := fun K => #{v | v ∈ K.supp ∧ v ∈ T}
  let n : H.ConnectedComponent → ℕ := fun K => #{v | v ∈ K.supp ∧ v ∉ T}
  have hP : ∀ K, P K ≤ t K + 2 * n K := by
    intro K
    refine (Finset.sum_le_sum fun v _ => hμ v).trans (le_of_eq ?_)
    simp only [t, n, Finset.card_filter, Finset.sum_filter]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h1 : v ∈ K.supp <;> by_cases h2 : v ∈ T <;> simp [h1, h2]
  have heven : ∀ K, Even (P K) := by
    intro K
    have h1 := even_verts_inter hM {x | dupProj T x ∈ K.supp} (by
      intro x y hxy hx
      by_cases e : dupProj T x = dupProj T y
      · simpa [← e] using hx
      · exact K.mem_supp_of_adj_mem_supp hx (show H.Adj _ _ from ⟨e, x, y, rfl, rfl, hxy⟩))
    convert h1 using 1
    have : (M.verts ∩ {x | dupProj T x ∈ K.supp}).ncard =
        #{x | x ∈ M.verts ∧ dupProj T x ∈ K.supp} := by
      rw [← Set.ncard_coe_finset]; congr 1; ext; simp
    rw [this, Finset.card_eq_sum_card_fiberwise (f := dupProj T)
      (t := univ.filter (· ∈ K.supp)) (by intro x hx; simp at hx ⊢; exact hx.2)]
    refine Finset.sum_congr rfl fun v hv => ?_
    simp only [μ]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨⟨h, hv⟩, rfl⟩
    · rintro ⟨⟨h, _⟩, h'⟩; exact ⟨h', h⟩
  -- `K` is connected, and its degrees are bounded by `μ`
  have hconn : ∀ K, 2 * (t K + n K) ≤ P K + 2 := by
    intro K
    have h1 := K.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
    have h2 := K.toSimpleGraph.sum_degrees_eq_twice_card_edges
    have h3 : ∑ v : K, K.toSimpleGraph.degree v ≤ P K := by
      refine (Finset.sum_le_sum fun v _ => hdeg K v).trans (le_of_eq ?_)
      exact (Finset.sum_subtype _ (fun v => by simp; rfl) μ).symm
    have h4 : Nat.card K = t K + n K := by
      have : Nat.card K = #{v | v ∈ K.supp} := by
        rw [← ConnectedComponent.ncard_supp, ← Set.ncard_coe_finset]; congr 1; ext; simp
      rw [this]
      simp only [t, n, Finset.card_filter]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases h1 : v ∈ K.supp <;> by_cases h2 : v ∈ T <;> simp [h1, h2]
    rw [h4, Nat.card_eq_fintype_card, ← edgeFinset_card] at h1
    omega
  have hloc : ∀ K, P K ≤ 2 * n K + 2 * if 2 ≤ t K then 1 else 0 := by
    intro K
    have h1 := hP K
    have h2 := hconn K
    obtain ⟨k, hk⟩ := heven K
    split_ifs <;> omega
  -- sum over the components
  have hsum := Finset.sum_le_sum fun K (_ : K ∈ univ) => hloc K
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.card_filter] at hsum
  have hPtot : ∑ K, P K = M.verts.ncard := by
    have h1 : M.verts.ncard = #{x | x ∈ M.verts} := by
      rw [← Set.ncard_coe_finset]; congr 1; ext; simp
    rw [h1, Finset.card_eq_sum_card_fiberwise (f := dupProj T) (t := univ) (by simp),
      ← Finset.sum_fiberwise univ H.connectedComponentMk]
    refine Finset.sum_congr rfl fun K _ => Finset.sum_congr (by ext; simp) fun v _ => ?_
    simp only [μ]
    congr 1
    ext x
    simp [and_comm]
  have hntot : ∑ K, n K = (Tᶜ).ncard := by
    have h1 : (Tᶜ).ncard = #{v | v ∉ T} := by
      rw [← Set.ncard_coe_finset]; congr 1; ext; simp
    rw [h1, Finset.card_eq_sum_card_fiberwise (f := H.connectedComponentMk) (t := univ) (by simp)]
    refine Finset.sum_congr rfl fun K _ => ?_
    simp only [n]
    congr 1
    ext v
    simp [and_comm]
  rw [hPtot, hntot] at hsum
  change m ≤ #{K | 2 ≤ t K}
  omega

/-- The hard direction of Gallai's theorem: if `m ≤ |W| + ∑_K ⌊|K ∩ T| / 2⌋` for all `W`, there are
`m` disjoint paths with different ends in `T`. -/
theorem gallai_S_paths [Finite V] (G : SimpleGraph V) : GallaiStatement G := by
  classical
  intro T m h
  have := Fintype.ofFinite V
  obtain ⟨M, hM, hm⟩ := exists_dup_matching G T m h
  have hgood := le_card_good_components hM hm
  set H := dupMap M
  obtain ⟨e⟩ : Nonempty (Fin m ↪ {K : H.ConnectedComponent // 2 ≤ #{v | v ∈ K.supp ∧ v ∈ T}}) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_fin, Fintype.card_subtype]
    exact hgood
  have hpath : ∀ K : H.ConnectedComponent, 2 ≤ #{v | v ∈ K.supp ∧ v ∈ T} →
      ∃ P : G.SPath (singletonLabel T), ∀ v ∈ P.walk.support, H.connectedComponentMk v = K := by
    intro K hK
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hK
    simp only [mem_filter, mem_univ, true_and] at ha hb
    obtain ⟨p, hp⟩ := (K.reachable_of_mem_supp ha.1 hb.1).exists_isPath
    refine ⟨⟨a, b, p.mapLe (dupMap_le M), hp.mapLe _, by simp [singletonLabel, ha.2],
      by simp [singletonLabel, hb.2], by simp [singletonLabel, ha.2, hb.2, hab]⟩, fun v hv => ?_⟩
    have hv' : v ∈ p.support := by simpa using hv
    rw [← (K.mem_supp_iff a).1 ha.1]
    exact ConnectedComponent.sound (p.takeUntil v hv').reachable.symm
  choose P hP using hpath
  refine ⟨fun i => P (e i).1 (e i).2, fun i j hij => ?_⟩
  rw [List.disjoint_left]
  intro v hi hj
  exact hij (e.injective (Subtype.ext ((hP _ _ v hi).symm.trans (hP _ _ v hj))))

open Classical in
/-- The easy direction of Gallai's theorem. -/
theorem IsPacking.le_gallaiValue [Finite V] {G : SimpleGraph V} {T : Set V} {m : ℕ}
    {P : Fin m → G.SPath (singletonLabel T)} (hP : IsPacking P) (W : Set V) :
    m ≤ G.gallaiValue T W := by
  have := Fintype.ofFinite V
  have hdisj : ∀ i j v, v ∈ (P i).walk.support → v ∈ (P j).walk.support → i = j := by
    intro i j v hi hj
    by_contra hij
    exact List.disjoint_left.1 (hP i j hij) hi hj
  have hT : ∀ v, (singletonLabel T v).isSome → v ∈ T := by
    intro v hv
    by_contra h
    simp [singletonLabel, h] at hv
  have hne : ∀ i, (P i).a ≠ (P i).b := fun i h => (P i).ne (congrArg _ h)
  let I : Finset (Fin m) := {i | ∃ v ∈ (P i).walk.support, v ∈ W}
  let J : Finset (Fin m) := {i | ¬ ∃ v ∈ (P i).walk.support, v ∈ W}
  have hIJ : #I + #J = m := by
    simpa [I, J] using Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
      (fun i => ∃ v ∈ (P i).walk.support, v ∈ W)
  -- paths that meet `W`
  have hI : #I ≤ W.ncard := by
    have : ∀ i : Fin m, ∃ v, i ∈ I → v ∈ (P i).walk.support ∧ v ∈ W := by
      intro i
      by_cases hi : ∃ v ∈ (P i).walk.support, v ∈ W
      · obtain ⟨v, hv⟩ := hi; exact ⟨v, fun _ => hv⟩
      · exact ⟨(P i).a, fun h => absurd (by simpa [I] using h) hi⟩
    choose f hf using this
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn f (fun i hi => (hf i hi).2) fun i hi j hj h => ?_
    exact hdisj i j _ (hf i hi).1 (h ▸ (hf j hj).1)
  -- paths that avoid `W`: both ends are in the same component
  have hJ : ∀ i ∈ J, ∃ K : (G.induce Wᶜ).ConnectedComponent,
      (P i).a ∈ Subtype.val '' K.supp ∧ (P i).b ∈ Subtype.val '' K.supp := by
    intro i hi
    have hi' : ∀ v ∈ (P i).walk.support, v ∈ Wᶜ := by
      intro v hv hvW
      simp only [J, mem_filter, mem_univ, true_and] at hi
      exact hi ⟨v, hv, hvW⟩
    let q := (P i).walk.induce Wᶜ hi'
    exact ⟨(G.induce Wᶜ).connectedComponentMk _, ⟨_, rfl, rfl⟩,
      ⟨_, ConnectedComponent.sound q.reachable.symm, rfl⟩⟩
  have hJ' : ∀ i : J, ∃ K : (G.induce Wᶜ).ConnectedComponent,
      (P i).a ∈ Subtype.val '' K.supp ∧ (P i).b ∈ Subtype.val '' K.supp := fun i => hJ i i.2
  choose κ hκa hκb using hJ'
  have hloc : ∀ K, #{i : J | κ i = K} ≤ (Subtype.val '' K.supp ∩ T).ncard / 2 := by
    intro K
    rw [Nat.le_div_iff_mul_le two_pos]
    let g : J × Bool → V := fun x => if x.2 then (P x.1).a else (P x.1).b
    have hg : ∀ x, g x ∈ (P x.1).walk.support := by
      rintro ⟨i, _ | _⟩
      · exact (P i).walk.end_mem_support
      · exact (P i).walk.start_mem_support
    have hc : #{i : J | κ i = K} * 2 =
        #(({i : J | κ i = K} : Finset J) ×ˢ (univ : Finset Bool)) := by
      rw [Finset.card_product]; rfl
    rw [hc, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn g ?_ ?_
    · rintro ⟨i, c⟩ hi
      have hi : κ i = K := by simpa using hi
      subst hi
      cases c
      · exact ⟨hκb i, hT _ (P i).hb⟩
      · exact ⟨hκa i, hT _ (P i).ha⟩
    · rintro ⟨i, c⟩ _ ⟨j, d⟩ _ h
      have e : i = j := Subtype.ext (hdisj i j _ (hg (i, c)) (h ▸ hg (j, d)))
      subst e
      cases c <;> cases d
      · rfl
      · exact absurd h.symm (hne i)
      · exact absurd h (hne i)
      · rfl
  rw [gallaiValue, finsum_eq_sum_of_fintype]
  have h1 : #J = ∑ K, #{i : J | κ i = K} := by
    have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset J)) (f := κ) (t := univ)
      (fun _ _ => by simp)
    rwa [Finset.card_univ, Fintype.card_coe] at this
  have h2 := Finset.sum_le_sum fun K (_ : K ∈ univ) => hloc K
  omega

/-- Gallai's theorem for paths that may have terminals in their interior. -/
theorem gallai_iff [Finite V] (G : SimpleGraph V) (T : Set V) (m : ℕ) :
    (∃ P : Fin m → G.SPath (singletonLabel T), IsPacking P) ↔
      ∀ W : Set V, m ≤ G.gallaiValue T W :=
  ⟨fun ⟨_, hP⟩ W => hP.le_gallaiValue W, gallai_S_paths G T m⟩

end SimpleGraph
