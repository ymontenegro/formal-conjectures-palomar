/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mader.Basic
public import Mader.TutteBerge

/-!
# Duplication of the nonterminals

The construction in the notes of Schrijver that reduces Gallai's theorem to the Tutte–Berge formula.
The graph `dup G T` has one copy of each vertex of `T` and two of each other vertex. Two different
vertices are adjacent if they are copies of the same vertex or of adjacent vertices.

If `m ≤ gallaiValue G T W` for all `W`, then `dup G T` has a matching that covers at least
`2m + 2|V \ T|` vertices (`exists_dup_matching`).
-/

@[expose] public section

namespace SimpleGraph
open Finset

variable {V : Type*}

/-- The vertices of the duplicated graph. -/
abbrev DupVert (T : Set V) := V ⊕ {v : V // v ∉ T}

/-- The vertex of which `x` is a copy. -/
def dupProj (T : Set V) : DupVert T → V := Sum.elim id Subtype.val

@[simp] lemma dupProj_inl (T : Set V) (v : V) : dupProj T (.inl v) = v := rfl
@[simp] lemma dupProj_inr (T : Set V) (v : {v : V // v ∉ T}) : dupProj T (.inr v) = v := rfl

/-- The duplicated graph. -/
def dup (G : SimpleGraph V) (T : Set V) : SimpleGraph (DupVert T) where
  Adj x y := x ≠ y ∧ (dupProj T x = dupProj T y ∨ G.Adj (dupProj T x) (dupProj T y))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm fun h => h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

open Classical in
/-- A sum over the copies as a sum over the vertices. -/
lemma sum_dupVert [Fintype V] (T : Set V) (f : DupVert T → ℕ) :
    ∑ x, f x = ∑ v, (f (.inl v) + if h : v ∉ T then f (.inr ⟨v, h⟩) else 0) := by
  rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun v => v ∉ T)
    (fun v => if h : v ∉ T then f (.inr ⟨v, h⟩) else 0)]
  rw [Finset.sum_eq_zero (s := univ.filter fun v => ¬ v ∉ T)
    (fun v hv => dite_eq_right (by simpa using hv)), add_zero]
  symm
  refine Finset.sum_bij' (fun v hv => ⟨v, by simpa using hv⟩) (fun v _ => v.1) ?_ ?_ ?_ ?_ ?_
  · simp
  · intro v _; simpa using v.2
  · simp
  · simp
  · intro v hv
    have : v ∉ T := by simpa using hv
    simp [this]

private lemma sum_div_two_le {α : Type*} (s : Finset α) (f : α → ℕ) :
    ∑ a ∈ s, f a / 2 ≤ (∑ a ∈ s, f a) / 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha]; omega

open Classical in
/-- Merging components of `G - W` does not decrease the value of Gallai. -/
lemma gallaiValue_le_of_map [Fintype V] (G : SimpleGraph V) (T W : Set V) {C : Type*} [Fintype C]
    (φ : (Wᶜ : Set V) → C) (hφ : ∀ v w, (G.induce Wᶜ).Adj v w → φ v = φ w) :
    G.gallaiValue T W ≤ W.ncard + ∑ c, #{v | φ v = c ∧ v.1 ∈ T} / 2 := by
  have hwalk : ∀ v w, (G.induce Wᶜ).Reachable v w → φ v = φ w := by
    rintro v w ⟨p⟩
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hφ _ _ h).trans ih
  let ψ : (G.induce Wᶜ).ConnectedComponent → C := Quot.lift φ hwalk
  have hψ : ∀ v, ψ ((G.induce Wᶜ).connectedComponentMk v) = φ v := fun _ => rfl
  rw [gallaiValue, finsum_eq_sum_of_fintype]
  refine Nat.add_le_add_left ?_ _
  have hK : ∀ K : (G.induce Wᶜ).ConnectedComponent, (Subtype.val '' K.supp ∩ T).ncard =
      #{v : (Wᶜ : Set V) | (G.induce Wᶜ).connectedComponentMk v = K ∧ v.1 ∈ T} := by
    intro K
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext v
    simp only [Set.mem_inter_iff, Set.mem_image, ConnectedComponent.mem_supp_iff, coe_filter,
      mem_univ, true_and, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, h⟩; exact ⟨a, ⟨ha, h⟩, rfl⟩
    · rintro ⟨a, ⟨ha, h⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, h⟩
  simp_rw [hK]
  rw [← Finset.sum_fiberwise univ ψ]
  refine Finset.sum_le_sum fun c _ => (sum_div_two_le _ _).trans (Nat.div_le_div_right ?_)
  refine le_of_eq ?_
  rw [Finset.card_eq_sum_card_fiberwise (f := (G.induce Wᶜ).connectedComponentMk)
    (t := univ.filter fun K => ψ K = c)]
  · refine Finset.sum_congr rfl fun K hK => ?_
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and] at hK ⊢
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨⟨hK, h⟩, rfl⟩
    · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h', h⟩
  · intro v hv
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
    exact hv.1

open Classical in
private lemma pointwise_le {t a b w : Prop} (hW : w ↔ a ∧ (t ∨ b)) (hb : b → ¬ t) :
    2 * (if w then 1 else 0) + (if ¬ w ∧ (t ∨ a ∨ b) then 1 else 0) ≤
      (if t then 1 else 0) + ((if a then 1 else 0) + if b then 1 else 0) := by
  by_cases ht : t <;> by_cases ha : a <;> by_cases hb' : b <;> simp_all

open Classical in
/-- Inequality (4) of the notes, written with odd components. -/
lemma dup_oddCount_le [Fintype V] (G : SimpleGraph V) (T : Set V) (m : ℕ)
    (h : ∀ W : Set V, m ≤ G.gallaiValue T W) (U : Set (DupVert T)) :
    2 * m + BergeMatching.oddCount (dup G T) U ≤ T.ncard + U.ncard := by
  let H := ((⊤ : (dup G T).Subgraph).deleteVerts U).coe
  have hmem : ∀ x, x ∉ U → x ∈ ((⊤ : (dup G T).Subgraph).deleteVerts U).verts := by
    intro x hx; simpa using hx
  let mk : ∀ x, x ∉ U → H.ConnectedComponent := fun x hx => H.connectedComponentMk ⟨x, hmem x hx⟩
  -- copies of the same vertex or of adjacent vertices are in the same component
  have hmk : ∀ x y hx hy, (dupProj T x = dupProj T y ∨ G.Adj (dupProj T x) (dupProj T y)) →
      mk x hx = mk y hy := by
    intro x y hx hy hxy
    by_cases e : x = y
    · subst e; rfl
    · apply ConnectedComponent.connectedComponentMk_eq_of_adj
      simp only [H, Subgraph.coe_adj, Subgraph.deleteVerts_adj, Subgraph.verts_top, Set.mem_univ,
        true_and, Subgraph.top_adj]
      exact ⟨hx, hy, e, hxy⟩
  let W : Set V := {v | ∀ x, dupProj T x = v → x ∈ U}
  have hr : ∀ v : (Wᶜ : Set V), ∃ x, dupProj T x = v ∧ x ∉ U := by
    rintro ⟨v, hv⟩
    by_contra hc
    push Not at hc
    exact hv hc
  choose r hr1 hr2 using hr
  let φ : (Wᶜ : Set V) → H.ConnectedComponent := fun v => mk (r v) (hr2 v)
  have key := (h W).trans (gallaiValue_le_of_map G T W φ fun v w hvw =>
    hmk _ _ (hr2 v) (hr2 w) (Or.inr (by rw [hr1, hr1]; exact hvw)))
  -- the component of each remaining vertex, as a total function
  let Φ : V → Option H.ConnectedComponent := fun v => if hv : v ∈ W then none else some (φ ⟨v, hv⟩)
  let κ : DupVert T → Option H.ConnectedComponent := fun x =>
    if hx : x ∈ U then none else some (mk x hx)
  have hκU : ∀ x, x ∈ U → κ x = none := fun x hx => dite_eq_left hx
  have hκ : ∀ x, x ∉ U → κ x = Φ (dupProj T x) := by
    intro x hx
    have hv : dupProj T x ∉ W := fun h => hx (h x rfl)
    simp only [κ, Φ, dite_eq_right hx, dite_eq_right hv]
    exact congrArg some (hmk _ _ hx (hr2 ⟨_, hv⟩) (Or.inl (hr1 ⟨_, hv⟩).symm))
  have hΦW : ∀ v, v ∈ W → Φ v = none := fun v hv => dite_eq_left hv
  let a : V → Prop := fun v => .inl v ∈ U
  let b : V → Prop := fun v => ∃ h : v ∉ T, Sum.inr ⟨v, h⟩ ∈ U
  have hW : ∀ v, v ∈ W ↔ a v ∧ (v ∈ T ∨ b v) := by
    intro v
    constructor
    · intro hv
      refine ⟨hv _ rfl, ?_⟩
      by_cases hT : v ∈ T
      · exact Or.inl hT
      · exact Or.inr ⟨hT, hv (.inr ⟨v, hT⟩) rfl⟩
    · rintro ⟨h1, h2⟩ (x | ⟨x, hx⟩) hxv
      · cases hxv; exact h1
      · cases hxv
        rcases h2 with h2 | ⟨_, h2⟩
        · exact absurd h2 hx
        · exact h2
  -- counts in each component
  let A := fun c : H.ConnectedComponent => #{v | Φ v = some c ∧ v ∈ T}
  let Z := fun c : H.ConnectedComponent => #{v | Φ v = some c ∧ v ∉ T ∧ (a v ∨ b v)}
  let F := fun c : H.ConnectedComponent => #{v | Φ v = some c ∧ v ∉ T ∧ ¬ (a v ∨ b v)}
  have hA : ∀ c, #{v : (Wᶜ : Set V) | φ v = c ∧ v.1 ∈ T} = A c := by
    intro c
    refine Finset.card_bij (fun v _ => v.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · rintro ⟨v, hv⟩ hh
      simp only [mem_filter, mem_univ, true_and] at hh ⊢
      refine ⟨?_, hh.2⟩
      simp only [Φ]
      rw [dite_eq_right hv, hh.1]
    · intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv
      have hvW : v ∉ W := fun h => by simp [hΦW v h] at hv
      refine ⟨⟨v, hvW⟩, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨?_, hv.2⟩
      have := hv.1
      simp only [Φ] at this
      rw [dite_eq_right hvW] at this
      exact Option.some_injective _ this
  have hK : ∀ c : H.ConnectedComponent, c.supp.ncard = A c + Z c + 2 * F c := by
    intro c
    have h1 : c.supp.ncard = #{x | κ x = some c} := by
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective, ← Set.ncard_coe_finset]
      congr 1
      ext x
      simp only [Set.mem_image, ConnectedComponent.mem_supp_iff, coe_filter, mem_univ, true_and,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨x, hx⟩, hc, rfl⟩
        have hx' : x ∉ U := by simpa using hx
        simp only [κ]
        rw [dite_eq_right hx', ← hc]
      · intro hx
        have hx' : x ∉ U := fun h => by simp [hκU x h] at hx
        simp only [κ] at hx
        rw [dite_eq_right hx'] at hx
        exact ⟨⟨x, hmem x hx'⟩, Option.some_injective _ hx, rfl⟩
    rw [h1, Finset.card_filter, sum_dupVert]
    simp only [A, Z, F, Finset.card_filter]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have e1 : κ (.inl v) = if a v then none else Φ v := by
      split_ifs with ha
      · exact hκU _ ha
      · exact hκ _ ha
    by_cases hT : v ∈ T
    · have hb : ¬ b v := fun ⟨h, _⟩ => h hT
      by_cases ha : a v
      · have : Φ v = none := hΦW v ((hW v).2 ⟨ha, Or.inl hT⟩)
        simp [e1, hT, ha, this]
      · simp [e1, hT, ha]
    · have e2 : κ (.inr ⟨v, hT⟩) = if b v then none else Φ v := by
        split_ifs with hb
        · obtain ⟨_, hb⟩ := hb; exact hκU _ hb
        · exact hκ _ fun h => hb ⟨hT, h⟩
      by_cases ha : a v <;> by_cases hb : b v
      · have : Φ v = none := hΦW v ((hW v).2 ⟨ha, Or.inr hb⟩)
        simp [e1, e2, hT, ha, hb, this]
      · simp [e1, e2, hT, ha, hb]
      · simp [e1, e2, hT, ha, hb]
      · by_cases hc : Φ v = some c <;> simp [e1, e2, hT, ha, hb, hc]
  have hodd : BergeMatching.oddCount (dup G T) U =
      ∑ c, if Odd (A c + Z c + 2 * F c) then 1 else 0 := by
    rw [← Finset.card_filter, ← Set.ncard_coe_finset]
    change H.oddComponents.ncard = _
    congr 1
    ext c
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, ← hK]
  have hloc : ∀ c, 2 * (A c / 2) + (if Odd (A c + Z c + 2 * F c) then 1 else 0) ≤ A c + Z c := by
    intro c
    split_ifs with ho
    · rw [Nat.odd_iff] at ho; omega
    · omega
  have hsum := Finset.sum_le_sum fun c (_ : c ∈ univ) => hloc c
  rw [Finset.sum_add_distrib, ← hodd, ← Finset.mul_sum] at hsum
  have key' : m ≤ W.ncard + ∑ c, A c / 2 := by
    refine key.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    convert hA c
  -- global counts, vertex by vertex
  have hAZ : ∑ c, (A c + Z c) = ∑ v, if v ∉ W ∧ (v ∈ T ∨ a v ∨ b v) then 1 else 0 := by
    have : ∀ c, A c + Z c = ∑ v, if Φ v = some c ∧ (v ∈ T ∨ a v ∨ b v) then 1 else 0 := by
      intro c
      simp only [A, Z, Finset.card_filter]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hT : v ∈ T <;> simp [hT]
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ W
    · simp [hΦW v hv, hv]
    · have : Φ v = some (φ ⟨v, hv⟩) := dite_eq_right hv
      by_cases hq : v ∈ T ∨ a v ∨ b v <;> simp [this, hv, hq]
  have cW : W.ncard = ∑ v, if v ∈ W then 1 else 0 := by
    rw [← Finset.card_filter, ← Set.ncard_coe_finset]; congr 1; ext; simp
  have cT : T.ncard = ∑ v, if v ∈ T then 1 else 0 := by
    rw [← Finset.card_filter, ← Set.ncard_coe_finset]; congr 1; ext; simp
  have cU : U.ncard = ∑ v, ((if a v then 1 else 0) + if b v then 1 else 0) := by
    have : U.ncard = ∑ x, if x ∈ U then 1 else 0 := by
      rw [← Finset.card_filter, ← Set.ncard_coe_finset]; congr 1; ext; simp
    rw [this, sum_dupVert]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hT : v ∈ T <;> simp [a, b, hT]
  have hglob : 2 * W.ncard + ∑ c, (A c + Z c) ≤ T.ncard + U.ncard := by
    rw [hAZ, cW, cT, cU, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    convert pointwise_le (hW v) fun ⟨h, _⟩ => h
  omega

/-- The matching of the duplicated graph. -/
theorem exists_dup_matching [Finite V] (G : SimpleGraph V) (T : Set V) (m : ℕ)
    (h : ∀ W : Set V, m ≤ G.gallaiValue T W) :
    ∃ M : (dup G T).Subgraph, M.IsMatching ∧ 2 * m + 2 * (Tᶜ).ncard ≤ M.verts.ncard := by
  have := Fintype.ofFinite V
  have hc : Nat.card (DupVert T) = T.ncard + 2 * (Tᶜ).ncard := by
    have h1 : Nat.card {v : V // v ∉ T} = (Tᶜ).ncard := Nat.card_coe_set_eq (Tᶜ)
    rw [Nat.card_sum, h1, ← Set.ncard_add_ncard_compl T]
    omega
  obtain ⟨M, hM, hk⟩ := BergeMatching.exists_isMatching_of_forall_oddCount (dup G T)
    (m + (Tᶜ).ncard) fun U => by
      have := dup_oddCount_le G T m h U
      omega
  exact ⟨M, hM, by omega⟩

end SimpleGraph
