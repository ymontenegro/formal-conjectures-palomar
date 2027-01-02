module

public import Statement
public import PaperLib.Combinatorics.Graph.TreePacking
public import TauCeti.Combinatorics.Graph.Connectivity.EdgeCut.Basic

/-! Empaquetamiento en un lado mínimo de corte pequeño. -/
@[expose] public section
namespace TJoins
open Finset Function
open scoped Classical
variable {V E : Type*}

/-- Se conserva el tipo de etiquetas al tomar el subgrafo inducido. -/
def inside (G : Multi V E) (X : Finset V) : Graph V E where
  vertexSet := ↑X
  edgeSet := {e | G.a e ∈ X ∧ G.b e ∈ X}
  IsLink e x y := (G.a e ∈ X ∧ G.b e ∈ X) ∧
    ((x = G.a e ∧ y = G.b e) ∨ (x = G.b e ∧ y = G.a e))
  isLink_symm _ _ := ⟨by intros; grind⟩
  eq_or_eq_of_isLink_of_isLink := by intros; grind
  edge_mem_iff_exists_isLink e := ⟨fun h => ⟨G.a e,G.b e,h,.inl ⟨rfl,rfl⟩⟩,fun ⟨_,_,h⟩ => h.1⟩
  left_mem_of_isLink := by
    rintro e x y ⟨⟨a,b⟩,⟨rfl,_⟩|⟨rfl,_⟩⟩
    · exact a
    · exact b

variable [Fintype V] [DecidableEq V] {G : Multi V E} {X : Finset V}
    {r : ℕ} {P : Fin r → Set V}

omit [Fintype V] in
private theorem part_incidence (hd : Pairwise (Disjoint on P)) (hc : (⋃ i, P i) = ↑X)
    (v : V) : ∑ i, bit (v ∈ P i) = bit (v ∈ X) := by
  have hv : v ∈ X ↔ ∃ i, v ∈ P i := by
    change v ∈ (X : Set V) ↔ _
    rw [← hc, Set.mem_iUnion]
  by_cases hx : v ∈ X
  · obtain ⟨i,hi⟩ := hv.mp hx
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [bit,hi,hx]
    · intro j _ hji
      have hn : v ∉ P j := fun h => Set.disjoint_left.mp (hd hji) h hi
      simp [bit,hn]
  · have hn (i) : v ∉ P i := fun h => hx (hv.mpr ⟨i,h⟩)
    simp [bit,hx,hn]

private theorem edge_budget (hd : Pairwise (Disjoint on P)) (hc : (⋃ i, P i) = ↑X)
    (e : E) :
    (∑ i, cross G (P i).toFinset e) ≤ cross G X e +
      2 * bit (e ∈ (inside G X).crossPartitionEdgeSet (Set.range P)) := by
  by_cases hs : ∃ i, G.a e ∈ P i ∧ G.b e ∈ P i
  · obtain ⟨i,ha,hb⟩ := hs
    have hz (j) : cross G (P j).toFinset e = 0 := by
      by_cases h : j = i
      · simp [cross, bit,h,ha,hb]
      have d := Set.disjoint_left.mp (hd h)
      have h₁ : G.a e ∉ P j := fun h' => d h' ha
      have h₂ : G.b e ∉ P j := fun h' => d h' hb
      simp [cross,bit,h₁,h₂]
    simp [hz]
  have hbound : (∑ i, cross G (P i).toFinset e) ≤ bit (G.a e ∈ X) + bit (G.b e ∈ X) := by
    rw [← part_incidence hd hc, ← part_incidence hd hc, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases ha : G.a e ∈ P i <;> by_cases hb : G.b e ∈ P i <;> simp [cross,bit,ha,hb]
  apply hbound.trans
  by_cases ha : G.a e ∈ X
  · by_cases hb : G.b e ∈ X
    · have hh : e ∈ (inside G X).crossPartitionEdgeSet (Set.range P) := by
        rw [Graph.mem_crossPartitionEdgeSet_iff]
        refine ⟨⟨ha,hb⟩,G.a e,G.b e,⟨⟨ha,hb⟩,.inl ⟨rfl,rfl⟩⟩,?_⟩
        rintro _ ⟨i,rfl⟩ h
        exact hs ⟨i,h⟩
      rw [show bit (e ∈ (inside G X).crossPartitionEdgeSet (Set.range P)) = 1 by simp [bit,hh]]
      simp [cross,bit,ha,hb]
    · simp [cross,bit,ha,hb]
  · by_cases hb : G.b e ∈ X <;> simp [cross,bit,ha,hb]

variable [Fintype E]

/-- En la suma de los cortes de las partes, cada arista exterior cuenta a lo
sumo una vez y cada arista entre partes a lo sumo dos. -/
theorem partition_bound (hd : Pairwise (Disjoint on P)) (hc : (⋃ i, P i) = ↑X) :
    (∑ i, cut G (P i).toFinset) ≤ cut G X +
      2 * ((inside G X).crossPartitionEdgeSet (Set.range P)).ncard := by
  have h (A : Set E) : A.ncard = ∑ e, bit (e ∈ A) := by
    have he : A.toFinset = univ.filter (· ∈ A) := by ext; simp
    rw [Set.ncard_eq_toFinset_card', he]
    unfold bit
    rw [← sum_filter]
    simp
  unfold cut
  rw [h, mul_sum, ← sum_add_distrib, sum_comm]
  exact sum_le_sum fun e _ => edge_budget hd hc e

def InternalTrees (G : Multi V E) (X : Finset V) (k : ℕ) : Prop :=
  ∃ B : Fin k → Finset E,
    (∀ i e, e ∈ B i → G.a e ∈ X ∧ G.b e ∈ X) ∧
    (∀ i j e, e ∈ B i → e ∈ B j → i = j) ∧
    ∀ i (Y : Finset V) x y, x ∈ X → y ∈ X → x ∈ Y → y ∉ Y →
      ∃ e ∈ B i, cross G Y e = 1

theorem pack_inside {k : ℕ} (hne : X.Nonempty) (hx : cut G X < 2*k)
    (hmin : ∀ Y : Finset V, Y.Nonempty → Y ⊂ X → 2*k ≤ cut G Y) :
    InternalTrees G X k := by
  let H := inside G X
  have hh : H.vertexSet.Nonempty := hne
  have hn := (H.exists_pairwiseDisjoint_isSpanningTree_iff_fin hh k).mpr
  suffices ∃ B : Fin k → Set E,
      (∀ i, B i ⊆ H.edgeSet ∧ (H.restrict (B i)).IsSpanningTree H) ∧ Pairwise (Disjoint on B) by
    obtain ⟨B,hB,hd⟩ := this
    refine ⟨fun i => (B i).toFinset, fun i e he => (hB i).1 (Set.mem_toFinset.mp he),
      fun i j e he he' => by
        by_contra hij
        exact Set.disjoint_left.mp (hd hij) (Set.mem_toFinset.mp he) (Set.mem_toFinset.mp he'), ?_⟩
    intro i Y x y xX yX xY yY
    have hr := (hB i).2.isTree.connected.reachable (x := x) (y := y) xX yX
    obtain ⟨e,he⟩ := hr.edgeCut_nonempty (S := (Y : Set V)) xY yY
    obtain ⟨a,b,hab,ha,hb⟩ := Graph.mem_edgeCut_iff.mp he
    refine ⟨e,Set.mem_toFinset.mpr hab.1,?_⟩
    change a ∈ Y at ha
    change b ∉ Y at hb
    rcases hab.2.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [cross,bit,ha,hb]
  apply hn
  intro r P hd hne' hc
  change (⋃ i, P i) = (X : Set V) at hc
  by_cases h : r ≤ 1
  · simp [Nat.sub_eq_zero_of_le h]
  have hsub (i) : P i ⊆ ↑X := hc ▸ Set.subset_iUnion P i
  have low (i : Fin r) : 2*k ≤ cut G (P i).toFinset := by
    obtain ⟨a,ha⟩ := hne' i
    have hcard : 1 < (univ : Finset (Fin r)).card := by simpa using Nat.lt_of_not_le h
    obtain ⟨j,_,hji⟩ := exists_mem_ne hcard i
    obtain ⟨b,hb⟩ := hne' j
    refine hmin _ ⟨a,Set.mem_toFinset.mpr ha⟩ ⟨fun v hv => hsub i (Set.mem_toFinset.mp hv),?_⟩
    exact fun hin => Set.disjoint_left.mp (hd hji) hb (Set.mem_toFinset.mp (hin (hsub j hb)))
  have hs := (sum_le_sum (s := univ) (fun i _ => low i)).trans (partition_bound hd hc)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_assoc, mul_comm r 2,
    mul_assoc, mul_comm r k] at hs
  rw [Nat.mul_sub, mul_one]
  change k * r - k ≤ ((inside G X).crossPartitionEdgeSet (Set.range P)).ncard
  omega

end TJoins
