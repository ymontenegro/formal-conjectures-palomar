/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import BorelCircleSquaring.Basic

/-!
# Rounding on finite patterns

The finite part of Lemma 5.4: the two choices made on a finite pattern of `ℤᵈ`, depending
measurably on the flow.

* `exists_correction`: a circulation on triangles making the flow integral on a boundary.
* `exists_inner_rounding`: integer values inside a finite set.
-/

@[expose] public noncomputable section

open MeasureTheory
namespace MarksUnger

/-- **Measurable rounding.** As `exists_rounding`, with `θ` a measurable function of the weights:
the vertex removed at each step and its neighbour depend only on the graph. -/
theorem exists_measurable_rounding {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (hH : H.Connected) :
    ∃ Θ : (V → ℝ) → V → V → ℝ, (∀ v w, Measurable fun t => Θ t v w) ∧ ∀ t : V → ℝ,
      (∀ v w, Θ t v w = -Θ t w v) ∧ (∀ v w, ¬ H.Adj v w → Θ t v w = 0) ∧
      (∀ v w, |Θ t v w| ≤ 1) ∧
      ((∃ m : ℤ, ∑ v, t v = m) → ∀ v, ∃ m : ℤ, t v + ∑ w, Θ t v w = m) := by
  suffices ∀ (n : ℕ) (s : Finset V), s.card = n → (H.induce (s : Set V)).Connected →
      ∃ Θ : (V → ℝ) → V → V → ℝ, (∀ v w, Measurable fun t => Θ t v w) ∧ ∀ t : V → ℝ,
        (∀ v w, Θ t v w = -Θ t w v) ∧ (∀ v w, ¬ H.Adj v w → Θ t v w = 0) ∧
        (∀ v w, |Θ t v w| ≤ 1) ∧ (∀ v w, v ∉ s → Θ t v w = 0) ∧
        ((∃ m : ℤ, ∑ v ∈ s, t v = m) → ∀ v ∈ s, ∃ m : ℤ, t v + ∑ w, Θ t v w = m) by
    have hc : (H.induce ((Finset.univ : Finset V) : Set V)).Connected := by
      rw [Finset.coe_univ]
      exact (SimpleGraph.induceUnivIso H).connected_iff.mpr hH
    obtain ⟨Θ, h0, h⟩ := this _ Finset.univ rfl hc
    exact ⟨Θ, h0, fun t => ⟨(h t).1, (h t).2.1, (h t).2.2.1,
      fun ht v => (h t).2.2.2.2 ht v (Finset.mem_univ v)⟩⟩
  intro n
  induction n with
  | zero =>
    intro s hs hc
    obtain ⟨⟨v, hv⟩⟩ := hc.nonempty
    simp [Finset.card_eq_zero.mp hs] at hv
  | succ n ih =>
    intro s hs hc
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hs
      exact ⟨0, fun _ _ => measurable_const, fun t => ⟨by simp, by simp, by simp, by simp, by simp⟩⟩
    have : Nontrivial (s : Set V) := by
      have : 1 < s.card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp this
      exact ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hab (congrArg Subtype.val h)⟩
    obtain ⟨⟨v, hv⟩, hv'⟩ := hc.exists_connected_induce_compl_singleton_of_finite_nontrivial
    have hv : v ∈ s := hv
    -- `s \ {v}` is still connected
    have hc' : (H.induce ((s.erase v : Finset V) : Set V)).Connected := by
      refine (SimpleGraph.Iso.connected_iff ?_).mp hv'
      refine ⟨⟨fun x => ⟨x.1.1, ?_⟩, fun x => ⟨⟨x.1, ?_⟩, ?_⟩, fun x => rfl, fun x => rfl⟩, Iff.rfl⟩
      · have h1 := x.1.2; have h2 := x.2
        simp only [Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨h1, fun h => h2 (Subtype.ext h)⟩
      · have := x.2; simp only [Finset.coe_erase, Set.mem_sdiff] at this; exact this.1
      · intro h
        have := x.2; simp only [Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff] at this
        exact this.2 (congrArg Subtype.val h)
    -- a neighbour of `v` inside `s`
    obtain ⟨⟨w, hw⟩, hvw⟩ := hc.preconnected.exists_adj_of_nontrivial ⟨v, hv⟩
    have hvw : H.Adj v w := hvw
    have hw : w ∈ s := hw
    have hne : v ≠ w := hvw.ne
    have hwe : w ∈ s.erase v := Finset.mem_erase.mpr ⟨hne.symm, hw⟩
    obtain ⟨Θ, hm, hΘ⟩ := ih (s.erase v) (by rw [Finset.card_erase_of_mem hv, hs]; rfl) hc'
    let T : (V → ℝ) → V → ℝ := fun t x => t x + if x = w then Int.fract (t v) else 0
    have hT : Measurable T := measurable_pi_iff.mpr fun x => by
      by_cases h : x = w
      · simp only [T, h, ite_true]
        exact (measurable_pi_apply w).add (measurable_pi_apply v).fract
      · simp only [T, h, ite_false, add_zero]; exact measurable_pi_apply x
    refine ⟨fun t x y => Θ (T t) x y + ((if x = w ∧ y = v then Int.fract (t v) else 0) -
      if x = v ∧ y = w then Int.fract (t v) else 0), fun x y => ?_, fun t => ?_⟩
    · refine ((hm x y).comp hT).add (Measurable.sub ?_ ?_)
      · exact Measurable.ite (.const _) (measurable_pi_apply v).fract measurable_const
      · exact Measurable.ite (.const _) (measurable_pi_apply v).fract measurable_const
    obtain ⟨a1, a2, a3, a4, a5'⟩ := hΘ (T t)
    set θ := Θ (T t) with hθ
    set r := Int.fract (t v) with hr
    have a5 := fun ht : ∃ m : ℤ, ∑ v ∈ s, t v = m => a5' (by
        obtain ⟨m, hm⟩ := ht
        refine ⟨m - ⌊t v⌋, ?_⟩
        simp only [T]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (s.erase v) w, ite_eq_left hwe]
        have := Finset.add_sum_erase s t hv
        have h2 := Int.floor_add_fract (t v)
        push_cast; linarith)
    have hθv : ∀ x, θ v x = 0 := fun x => a4 v x (Finset.notMem_erase v s)
    have hθv' : ∀ x, θ x v = 0 := fun x => by rw [a1, hθv, neg_zero]
    let η : V → V → ℝ := fun x y => (if x = w ∧ y = v then r else 0) - if x = v ∧ y =
        w then r else 0
    have hr0 : 0 ≤ r := Int.fract_nonneg _
    have hr1 : r < 1 := Int.fract_lt_one _
    change (∀ x y, θ x y + η x y = -(θ y x + η y x)) ∧ (∀ x y, ¬ H.Adj x y → θ x y + η x y = 0) ∧
      (∀ x y, |θ x y + η x y| ≤ 1) ∧ (∀ x y, x ∉ s → θ x y + η x y = 0) ∧ _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y
      simp only [η]
      have e1 : (if x = w ∧ y = v then r else 0) = if y = v ∧ x = w then r else 0 :=
        if_congr and_comm rfl rfl
      have e2 : (if x = v ∧ y = w then r else 0) = if y = w ∧ x = v then r else 0 :=
        if_congr and_comm rfl rfl
      rw [a1 x y, e1, e2]; ring
    · intro x y h
      have h1 : ¬ (x = w ∧ y = v) := by rintro ⟨rfl, rfl⟩; exact h hvw.symm
      have h2 : ¬ (x = v ∧ y = w) := by rintro ⟨rfl, rfl⟩; exact h hvw
      simp [η, h1, h2, a2 x y h]
    · intro x y
      by_cases h1 : x = w ∧ y = v
      · obtain ⟨rfl, rfl⟩ := h1
        simp only [η, hθv', and_self, ite_true, hne.symm, false_and, ite_false]
        rw [abs_le]; constructor <;> linarith
      by_cases h2 : x = v ∧ y = w
      · obtain ⟨rfl, rfl⟩ := h2
        simp only [η, hθv, and_self, ite_true, hne, false_and, ite_false]
        rw [abs_le]; constructor <;> linarith
      · simpa [η, h1, h2] using a3 x y
    · intro x y hx
      have h1 : ¬ (x = w ∧ y = v) := by rintro ⟨rfl, _⟩; exact hx hw
      have h2 : ¬ (x = v ∧ y = w) := by rintro ⟨rfl, _⟩; exact hx hv
      simp [η, h1, h2, a4 x y fun h => hx (Finset.mem_of_mem_erase h)]
    · intro ht x hx
      change ∃ m : ℤ, t x + ∑ y, (θ x y + η x y) = m
      have hη : ∑ y, η x y = (if x = w then r else 0) - if x = v then r else 0 := by
        simp only [η, Finset.sum_sub_distrib]
        congr 1
        · by_cases h : x = w <;> simp [h]
        · by_cases h : x = v <;> simp [h]
      rw [Finset.sum_add_distrib, hη]
      by_cases h : x = v
      · subst h
        refine ⟨⌊t x⌋, ?_⟩
        have h2 := Int.floor_add_fract (t x)
        simp only [hθv, Finset.sum_const_zero, hne, ite_false, ite_true]
        linarith
      · obtain ⟨m, hm⟩ := a5 ht x (Finset.mem_erase.mpr ⟨h, hx⟩)
        refine ⟨m, ?_⟩
        rw [← hm]; simp only [T, h, ite_false]; ring

variable {d : ℕ}

/-- The neighbours of `u`, including `u`. -/
def nbhd (u : Fin d → ℤ) : Finset (Fin d → ℤ) := (steps d).image (u + ·)

lemma mem_nbhd {u v : Fin d → ℤ} : v ∈ nbhd u ↔ IsStep (v - u) := by
  simp only [nbhd, Finset.mem_image, mem_steps]
  exact ⟨fun ⟨g, hg, h⟩ => by rw [← h]; simpa using hg, fun h => ⟨v - u, h, by abel⟩⟩

lemma isStep_neg {g : Fin d → ℤ} (h : IsStep g) : IsStep (-g) := fun i => by simpa using h i

lemma isStep_comm {u v : Fin d → ℤ} : IsStep (v - u) ↔ IsStep (u - v) :=
  ⟨fun h => by simpa using isStep_neg h, fun h => by simpa using isStep_neg h⟩

lemma adj_iff {u v : Fin d → ℤ} : (latticeGraph d).Adj u v ↔ u ≠ v ∧ IsStep (v - u) := Iff.rfl

/-- A sum over the steps from `u` is a sum over any set containing the support and the
neighbours. -/
lemma sum_steps {R : Type*} [AddCommMonoid R] {u : Fin d → ℤ} {F : (Fin d → ℤ) → R}
    {W : Finset (Fin d → ℤ)} (hW : nbhd u ⊆ W) (hF : ∀ v ∈ W, F v ≠ 0 → IsStep (v - u)) :
    ∑ g ∈ steps d, F (u + g) = ∑ v ∈ W, F v := by
  have : ∑ g ∈ steps d, F (u + g) = ∑ v ∈ nbhd u, F v := by
    rw [nbhd, Finset.sum_image fun a _ b _ h => add_left_cancel h]
  rw [this]
  refine Finset.sum_subset hW fun v hv hn => ?_
  by_contra h
  exact hn (mem_nbhd.mpr (hF v hv h))

/-- An antisymmetric flow on `ℤᵈ`, carried by the edges and with integer divergence. -/
structure IsFlow (φ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) : Prop where
  anti : ∀ u v, φ u v = -φ v u
  support : ∀ u v, φ u v ≠ 0 → IsStep (v - u)
  integral : ∀ u, ∃ m : ℤ, ∑ g ∈ steps d, φ u (u + g) = m

/-- An admissible region: connected and with connected complement. -/
def Admissible (S : Finset (Fin d → ℤ)) : Prop :=
  ((latticeGraph d).induce (S : Set (Fin d → ℤ))).Preconnected ∧
    ((latticeGraph d).induce (S : Set (Fin d → ℤ))ᶜ).Preconnected

/-- The boundary edges, oriented outwards. -/
def bdry (S : Finset (Fin d → ℤ)) : Finset ((Fin d → ℤ) × (Fin d → ℤ)) := by
  classical
  exact (S ×ˢ S.biUnion nbhd).filter fun p => p.2 ∉ S ∧ (latticeGraph d).Adj p.1 p.2

lemma mem_bdry {S : Finset (Fin d → ℤ)} {p : (Fin d → ℤ) × (Fin d → ℤ)} :
    p ∈ bdry S ↔ p.1 ∈ S ∧ p.2 ∉ S ∧ (latticeGraph d).Adj p.1 p.2 := by
  simp only [bdry, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, p.1, h.1, mem_nbhd.mpr h.2.2.2⟩, h.2⟩⟩

/-- Two boundary edges are adjacent if they lie in a common triangle. -/
def bdryGraph (S : Finset (Fin d → ℤ)) : SimpleGraph (bdry S) where
  Adj p q := (p.1.1 = q.1.1 ∧ (latticeGraph d).Adj p.1.2 q.1.2) ∨
    (p.1.2 = q.1.2 ∧ (latticeGraph d).Adj p.1.1 q.1.1)
  symm := ⟨fun _ _ h => h.imp (fun h => ⟨h.1.symm, h.2.symm⟩) fun h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.2.ne rfl) fun h => h.2.ne rfl⟩

lemma bdryGraph_connected {S : Finset (Fin d → ℤ)} (hS : Admissible S) (hne : (bdry S).Nonempty) :
    (bdryGraph S).Connected := by
  obtain ⟨e₀, he₀⟩ := hne
  let R : bdry S → Prop := (bdryGraph S).Reachable ⟨e₀, he₀⟩
  let E : (Fin d → ℤ) → (Fin d → ℤ) → Prop := fun x y =>
    (∃ h : (x, y) ∈ bdry S, R ⟨(x, y), h⟩) ∨ ∃ h : (y, x) ∈ bdry S, R ⟨(y, x), h⟩
  have key : ∀ e : bdry S, R e := by
    rintro ⟨⟨x, y⟩, he⟩
    have hb := mem_bdry.mp he
    have := boundary_connected (S := (S : Set (Fin d → ℤ))) hS.1 hS.2 (E := E)
      (fun x y h => h.symm) (fun x y h => by
        rcases h with ⟨h, _⟩ | ⟨h, _⟩
        · have := mem_bdry.mp h
          exact ⟨this.2.2, fun h => this.2.1 (h.mp this.1)⟩
        · have := mem_bdry.mp h
          exact ⟨this.2.2.symm, fun h => this.2.1 (h.mpr this.1)⟩)
      (fun x y z h hxz hyz hs => by
        rcases h with ⟨h, hr⟩ | ⟨h, hr⟩
        · have hb := mem_bdry.mp h
          have hz : z ∉ S := fun hz => hs ⟨fun _ => hz, fun _ => hb.1⟩
          have hz' : (x, z) ∈ bdry S := mem_bdry.mpr ⟨hb.1, hz, hxz⟩
          exact Or.inl ⟨hz', hr.trans (SimpleGraph.Adj.reachable (Or.inl ⟨rfl, hyz⟩))⟩
        · have hb := mem_bdry.mp h
          have hz : z ∈ S := by
            by_contra hz
            exact hs ⟨fun h => absurd h hb.2.1, fun h => absurd h hz⟩
          have hz' : (z, x) ∈ bdry S := mem_bdry.mpr ⟨hz, hb.2.1, hxz.symm⟩
          exact Or.inr ⟨hz', hr.trans (SimpleGraph.Adj.reachable (Or.inr ⟨rfl, hyz⟩))⟩)
      (x₀ := e₀.1) (y₀ := e₀.2) (Or.inl ⟨he₀, SimpleGraph.Reachable.refl _⟩) (x := x) (y := y)
      hb.2.2 (fun h => hb.2.1 (h.mp hb.1))
    rcases this with ⟨h, hr⟩ | ⟨h, hr⟩
    · exact hr
    · exact absurd hb.1 (mem_bdry.mp h).2.1
  have : Nonempty (bdry S) := ⟨⟨e₀, he₀⟩⟩
  exact ⟨fun a b => (key a).symm.trans (key b)⟩

/-- The flow out through the boundary is an integer. -/
lemma sum_bdry {S : Finset (Fin d → ℤ)} {φ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (h : IsFlow φ) :
    ∃ m : ℤ, ∑ p : bdry S, φ p.1.1 p.1.2 = m := by
  classical
  choose m hm using h.integral
  refine ⟨∑ u ∈ S, m u, ?_⟩
  set B : Finset (Fin d → ℤ) := S ∪ S.biUnion nbhd with hB
  have e1 : ∀ u ∈ S, (m u : ℝ) = ∑ v ∈ S, φ u v + ∑ v ∈ B \ S, φ u v := fun u hu => by
    rw [← hm, sum_steps (W := B) ((Finset.subset_biUnion_of_mem nbhd hu).trans
      Finset.subset_union_right) fun v _ => h.support u v, add_comm,
      Finset.sum_sdiff Finset.subset_union_left]
  have e2 : ∑ u ∈ S, ∑ v ∈ S, φ u v = 0 := by
    have : ∑ u ∈ S, ∑ v ∈ S, φ u v = -∑ u ∈ S, ∑ v ∈ S, φ u v := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun v _ => h.anti v u
    linarith
  push_cast
  rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, e2, zero_add, ← Finset.sum_product',
    Finset.sum_coe_sort (bdry S) fun p => φ p.1 p.2]
  refine Finset.sum_subset (fun p hp => ?_) fun p hp hn => ?_
  · have := mem_bdry.mp hp
    refine Finset.mem_product.mpr ⟨this.1, Finset.mem_sdiff.mpr ⟨?_, this.2.1⟩⟩
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, this.1, mem_nbhd.mpr this.2.2.2⟩)
  · by_contra h0
    have hp := Finset.mem_product.mp hp
    have h2 := (Finset.mem_sdiff.mp hp.2).2
    exact hn (mem_bdry.mpr ⟨hp.1, h2, fun e => h2 (e ▸ hp.1), h.support _ _ h0⟩)

/-- `S` separates two vertices of the triple. -/
def Cuts (S : Finset (Fin d → ℤ)) (u v w : Fin d → ℤ) : Prop :=
  ¬ (u ∈ S ↔ v ∈ S) ∨ ¬ (u ∈ S ↔ w ∈ S)

/-- **Correction on a boundary.** An alternating function on the triangles cut by `S`; summed over
the third vertex, it makes the flow on the boundary of `S` integral. -/
theorem exists_correction (S : Finset (Fin d → ℤ)) :
    ∃ τ : ((Fin d → ℤ) → (Fin d → ℤ) → ℝ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → ℝ,
      (∀ u v w, Measurable fun φ => τ φ u v w) ∧
      (∀ φ u v w, τ φ u v w = -τ φ v u w) ∧ (∀ φ u v w, τ φ u v w = -τ φ u w v) ∧
      (∀ φ u v w, τ φ u v w ≠ 0 →
        (latticeGraph d).Adj u v ∧ (latticeGraph d).Adj u w ∧ (latticeGraph d).Adj v w ∧
            Cuts S u v w) ∧
      (∀ φ u v w, |τ φ u v w| ≤ 6) ∧
      (Admissible S → ∀ φ, IsFlow φ → ∀ u v, (latticeGraph d).Adj u v → ¬ (u ∈ S ↔ v ∈ S) →
        ∃ m : ℤ, φ u v + ∑ g ∈ steps d, τ φ u v (u + g) = m) := by
  classical
  by_cases hS : Admissible S ∧ (bdry S).Nonempty
  swap
  · refine ⟨fun _ _ _ _ => 0, by simp, by simp, by simp, by simp, by simp, ?_⟩
    intro hR φ _ u v huv hs
    refine absurd ⟨hR, ?_⟩ hS
    by_cases hu : u ∈ S
    · exact ⟨(u, v), mem_bdry.mpr ⟨hu, fun hv => hs ⟨fun _ => hv, fun _ => hu⟩, huv⟩⟩
    · refine ⟨(v, u), mem_bdry.mpr ⟨?_, hu, huv.symm⟩⟩
      by_contra hv
      exact hs ⟨fun h => absurd h hu, fun h => absurd h hv⟩
  obtain ⟨Θ, hm, hΘ⟩ := exists_measurable_rounding (bdryGraph S) (bdryGraph_connected hS.1 hS.2)
  let ρ : ((Fin d → ℤ) → (Fin d → ℤ) → ℝ) → bdry S → ℝ := fun φ e => φ e.1.1 e.1.2
  have hρ : Measurable ρ := measurable_pi_iff.mpr fun e =>
    (measurable_pi_apply e.1.2).comp (measurable_pi_apply e.1.1)
  let t : ((Fin d → ℤ) → (Fin d → ℤ) → ℝ) → (Fin d → ℤ) × (Fin d → ℤ) →
      (Fin d → ℤ) × (Fin d → ℤ) → ℝ := fun φ p q =>
    if h : p ∈ bdry S ∧ q ∈ bdry S then Θ (ρ φ) ⟨p, h.1⟩ ⟨q, h.2⟩ else 0
  have tm : ∀ p q, Measurable fun φ => t φ p q := fun p q => by
    by_cases h : p ∈ bdry S ∧ q ∈ bdry S
    · simp only [t, h, and_self, dite_true]; exact (hm _ _).comp hρ
    · simp only [t, h, dite_false]; exact measurable_const
  have ta : ∀ φ p q, t φ p q = -t φ q p := fun φ p q => by
    by_cases h : p ∈ bdry S ∧ q ∈ bdry S
    · simp only [t, h, and_self, dite_true]; exact (hΘ _).1 _ _
    · have h' : ¬ (q ∈ bdry S ∧ p ∈ bdry S) := fun h' => h h'.symm
      simp only [t, h, h', dite_false, neg_zero]
  have ts : ∀ φ p q, t φ p q ≠ 0 → p ∈ bdry S ∧ q ∈ bdry S ∧
      ((p.1 = q.1 ∧ (latticeGraph d).Adj p.2 q.2) ∨ (p.2 = q.2 ∧ (latticeGraph d).Adj p.1 q.1)) :=
    fun φ p q h0 => by
    by_cases h : p ∈ bdry S ∧ q ∈ bdry S
    · refine ⟨h.1, h.2, ?_⟩
      simp only [t, h, and_self, dite_true] at h0
      by_contra hn
      exact h0 ((hΘ _).2.1 ⟨p, h.1⟩ ⟨q, h.2⟩ hn)
    · simp only [t, h, dite_false, ne_eq, not_true] at h0
  have tb : ∀ φ p q, |t φ p q| ≤ 1 := fun φ p q => by
    by_cases h : p ∈ bdry S ∧ q ∈ bdry S
    · simp only [t, h, and_self, dite_true]; exact (hΘ _).2.2.1 _ _
    · simp [t, h]
  -- the two kinds of triangle: one vertex inside, or two
  let A : ((Fin d → ℤ) → (Fin d → ℤ) → ℝ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → ℝ :=
    fun φ x y z => t φ (x, y) (x, z) + t φ (y, z) (x, z)
  have As : ∀ φ x y z, A φ x y z ≠ 0 → (latticeGraph d).Adj x y ∧ (latticeGraph d).Adj x z ∧
      (latticeGraph d).Adj y z ∧ Cuts S x y z := by
    intro φ x y z h
    have : t φ (x, y) (x, z) ≠ 0 ∨ t φ (y, z) (x, z) ≠ 0 := by
      by_contra hn; push Not at hn; exact h (by simp only [A, hn.1, hn.2, add_zero])
    rcases this with h | h
    · obtain ⟨h1, h2, h3⟩ := ts _ _ _ h
      have h1 := mem_bdry.mp h1; have h2 := mem_bdry.mp h2
      have h3 : (latticeGraph d).Adj y z := h3.elim (fun h => h.2) fun h => absurd rfl h.2.ne
      exact ⟨h1.2.2, h2.2.2, h3, Or.inl fun h => h1.2.1 (h.mp h1.1)⟩
    · obtain ⟨h1, h2, h3⟩ := ts _ _ _ h
      have h1 := mem_bdry.mp h1; have h2 := mem_bdry.mp h2
      have h3 : (latticeGraph d).Adj y x := h3.elim (fun h => absurd rfl h.2.ne) fun h => h.2
      exact ⟨h3.symm, h2.2.2, h1.2.2, Or.inr fun h => h2.2.1 (h.mp h2.1)⟩
  refine ⟨fun φ x y z => A φ x y z + A φ y z x + A φ z x y, fun u v w => ?_, fun φ u v w => ?_,
    fun φ u v w => ?_, fun φ u v w h => ?_, fun φ u v w => ?_, fun _ φ hφ => ?_⟩
  · exact ((((tm _ _).add (tm _ _)).add ((tm _ _).add (tm _ _))).add ((tm _ _).add (tm _ _)))
  · simp only [A]
    linarith [ta φ (u, v) (u, w), ta φ (v, w) (u, w), ta φ (v, w) (v, u), ta φ (w, u) (v, u),
      ta φ (w, u) (w, v), ta φ (u, v) (w, v)]
  · simp only [A]
    linarith [ta φ (u, v) (u, w), ta φ (v, w) (u, w), ta φ (v, w) (v, u), ta φ (w, u) (v, u),
      ta φ (w, u) (w, v), ta φ (u, v) (w, v)]
  · have : A φ u v w ≠ 0 ∨ A φ v w u ≠ 0 ∨ A φ w u v ≠ 0 := by
      by_contra hn; push Not at hn
      exact h (by simp only [hn.1, hn.2.1, hn.2.2, add_zero])
    rcases this with h | h | h
    · exact As _ _ _ _ h
    · obtain ⟨a, b, c, e⟩ := As _ _ _ _ h
      exact ⟨b.symm, c.symm, a, by unfold Cuts at e ⊢; tauto⟩
    · obtain ⟨a, b, c, e⟩ := As _ _ _ _ h
      exact ⟨c, a.symm, b.symm, by unfold Cuts at e ⊢; tauto⟩
  · have b1 := fun p q => abs_le.mp (tb φ p q)
    simp only [A]
    rw [abs_le]
    constructor <;> linarith [(b1 (u, v) (u, w)).1, (b1 (v, w) (u, w)).1, (b1 (v, w) (v, u)).1,
      (b1 (w, u) (v, u)).1, (b1 (w, u) (w, v)).1, (b1 (u, v) (w, v)).1, (b1 (u, v) (u, w)).2,
      (b1 (v, w) (u, w)).2, (b1 (v, w) (v, u)).2, (b1 (w, u) (v, u)).2, (b1 (w, u) (w, v)).2,
      (b1 (u, v) (w, v)).2]
  · have hint := (hΘ (ρ φ)).2.2.2 (sum_bdry hφ)
    -- the case oriented outwards
    have main : ∀ u v, ∀ huv : (u, v) ∈ bdry S,
        ∑ g ∈ steps d, (A φ u v (u + g) + A φ v (u + g) u + A φ (u + g) u v) =
          ∑ q, Θ (ρ φ) ⟨(u, v), huv⟩ q := by
      intro u v huv
      have hb := mem_bdry.mp huv
      have z : ∀ p q, p ∉ bdry S → t φ p q = 0 := fun p q h => by simp [t, h]
      have z' : ∀ p q, q ∉ bdry S → t φ p q = 0 := fun p q h => by simp [t, h]
      have hvx : ∀ x, (v, x) ∉ bdry S := fun x h => hb.2.1 (mem_bdry.mp h).1
      have hxu : ∀ x, (x, u) ∉ bdry S := fun x h => (mem_bdry.mp h).2.1 hb.1
      have e1 : ∀ w, A φ u v w + A φ v w u + A φ w u v = t φ (u, v) (u, w) + t φ (u, v) (w, v) :=
        fun w => by
        simp only [A, z _ _ (hvx _), z _ _ (hxu _)]; ring
      simp_rw [e1]
      let B : Finset (Fin d → ℤ) :=
        nbhd u ∪ ((bdry S).image Prod.fst ∪ (bdry S).image Prod.snd)
      have e2 : ∑ q, Θ (ρ φ) ⟨(u, v), huv⟩ q = ∑ q ∈ bdry S, t φ (u, v) q := by
        rw [← Finset.sum_coe_sort (bdry S)]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [t, huv, q.2, and_self, dite_true]
      have e3 : ∑ q ∈ bdry S, t φ (u, v) q = ∑ q ∈ B ×ˢ B, t φ (u, v) q := by
        refine Finset.sum_subset (fun q hq => ?_) fun q _ h => z' _ _ h
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))
      have e4 : ∀ a b, t φ (u, v) (a, b) = (if a = u then t φ (u, v) (u, b) else 0) +
          if b = v then t φ (u, v) (a, v) else 0 := by
        intro a b
        have t0 : ∀ p, t φ p p = 0 := fun p => by linarith [ta φ p p]
        by_cases ha : a = u <;> by_cases hbv : b = v
        · subst ha; subst hbv; simp [t0]
        · subst ha; simp [hbv]
        · subst hbv; simp [ha]
        · simp only [ha, hbv, ite_false, add_zero]
          by_contra h
          rcases (ts _ _ _ h).2.2 with h | h
          · exact ha h.1.symm
          · exact hbv h.1.symm
      have hu : u ∈ B := Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst huv))
      have hv : v ∈ B := Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd huv))
      rw [e2, e3, Finset.sum_product,
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => e4 a b]
      simp_rw [Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq', hu, ite_true]
        refine sum_steps (F := fun w => t φ (u, v) (u, w)) Finset.subset_union_left
          fun w _ h => ?_
        exact (mem_bdry.mp (ts _ _ _ h).2.1).2.2.2
      · simp only [Finset.sum_ite_eq', hv, ite_true]
        refine sum_steps (F := fun w => t φ (u, v) (w, v)) Finset.subset_union_left
          fun w _ h => ?_
        rcases (ts _ _ _ h).2.2 with h | h
        · exact absurd rfl h.2.ne
        · exact h.2.2
    intro u v huv hs
    by_cases hu : u ∈ S
    · have hb : (u, v) ∈ bdry S := mem_bdry.mpr ⟨hu, fun hv => hs ⟨fun _ => hv, fun _ => hu⟩, huv⟩
      rw [main u v hb]
      exact hint ⟨(u, v), hb⟩
    · have hv : v ∈ S := by
        by_contra hv
        exact hs ⟨fun h => absurd h hu, fun h => absurd h hv⟩
      have hb : (v, u) ∈ bdry S := mem_bdry.mpr ⟨hv, hu, huv.symm⟩
      obtain ⟨m, hm⟩ := hint ⟨(v, u), hb⟩
      refine ⟨-m, ?_⟩
      rw [← main v u hb] at hm
      have hsupp : ∀ x y w, A φ x y w + A φ y w x + A φ w x y ≠ 0 → IsStep (w - x) ∧
          IsStep (w - y) := by
        intro x y w h
        have : A φ x y w ≠ 0 ∨ A φ y w x ≠ 0 ∨ A φ w x y ≠ 0 := by
          by_contra hn; push Not at hn
          exact h (by simp only [hn.1, hn.2.1, hn.2.2, add_zero])
        rcases this with h | h | h
        · obtain ⟨a, b, c, e⟩ := As _ _ _ _ h; exact ⟨b.2, c.2⟩
        · obtain ⟨a, b, c, e⟩ := As _ _ _ _ h; exact ⟨c.symm.2, a.2⟩
        · obtain ⟨a, b, c, e⟩ := As _ _ _ _ h; exact ⟨a.symm.2, b.symm.2⟩
      rw [sum_steps (F := fun w => A φ u v w + A φ v w u + A φ w u v) (W := nbhd u ∪ nbhd v)
        Finset.subset_union_left fun w _ h => (hsupp _ _ _ h).1]
      rw [sum_steps (F := fun w => A φ v u w + A φ u w v + A φ w v u) (W := nbhd u ∪ nbhd v)
        Finset.subset_union_right fun w _ h => (hsupp _ _ _ h).1] at hm
      have : ∀ w, A φ u v w + A φ v w u + A φ w u v = -(A φ v u w + A φ u w v + A φ w v u) :=
        fun w => by
        simp only [A]
        linarith [ta φ (u, v) (u, w), ta φ (v, w) (u, w), ta φ (v, w) (v, u), ta φ (w, u) (v, u),
          ta φ (w, u) (w, v), ta φ (u, v) (w, v)]
      simp_rw [this]
      rw [Finset.sum_neg_distrib, hφ.anti u v]
      have hm' : φ v u + ∑ w ∈ nbhd u ∪ nbhd v, (A φ v u w + A φ u w v + A φ w v u) = m := hm
      push_cast; linarith

/-- **Interior.** A measurable choice of integer values on a finite set `K`, between the floor and
the ceiling of the flow and with the same divergence inside `K`. -/
theorem exists_inner_rounding (K : Finset (Fin d → ℤ)) :
    ∃ Ψ : ((Fin d → ℤ) → (Fin d → ℤ) → ℝ) → (Fin d → ℤ) → (Fin d → ℤ) → ℤ,
      (∀ u v, Measurable fun φ => Ψ φ u v) ∧
      ∀ φ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ, (∀ u v, φ u v = -φ v u) → (∀ u ∈ K, ∃ m : ℤ, ∑ v ∈ K,
          φ u v = (m : ℝ)) →
        (∀ u ∈ K, ∀ v ∈ K, Ψ φ u v = -Ψ φ v u) ∧
        (∀ u ∈ K, ∀ v ∈ K, ⌊φ u v⌋ ≤ Ψ φ u v ∧ Ψ φ u v ≤ ⌈φ u v⌉) ∧
        ∀ u ∈ K, ∑ v ∈ K, (Ψ φ u v : ℝ) = ∑ v ∈ K, φ u v := by
  classical
  let G : Set ((Fin d → ℤ) → (Fin d → ℤ) → ℝ) :=
    {φ | (∀ u v : K, φ u v = -φ v u) ∧ ∀ u : K, ∃ m : ℤ, ∑ v : K, φ u v = m}
  let D : (K → K → ℤ) → Set ((Fin d → ℤ) → (Fin d → ℤ) → ℝ) := fun q =>
    {φ | (∀ u v, q u v = -q v u) ∧ (∀ u v : K, ⌊φ u v⌋ ≤ q u v ∧ q u v ≤ ⌈φ u v⌉) ∧
      ∀ u : K, ∑ v : K, (q u v : ℝ) = ∑ v : K, φ u v}
  have ev : ∀ u v : Fin d → ℤ, Measurable fun φ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ => φ u v :=
    fun u v => (measurable_pi_apply v).comp (measurable_pi_apply u)
  have es : ∀ u : K, Measurable fun φ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ => ∑ v : K, φ u v :=
    fun u => Finset.measurable_sum _ fun v _ => ev u v
  have mG : MeasurableSet G := by
    refine MeasurableSet.inter (s₁ := {φ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ | ∀ u v : K, φ u v =
        -φ v u})
      (s₂ := {φ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ | ∀ u : K, ∃ m : ℤ, ∑ v : K, φ u v = m}) ?_ ?_
    · simp only [Set.ofPred_forall]
      exact .iInter fun u => .iInter fun v => measurableSet_eq_fun (ev _ _) (ev _ _).neg
    · simp only [Set.ofPred_forall, Set.ofPred_exists]
      exact .iInter fun u => .iUnion fun m => measurableSet_eq_fun (es u) measurable_const
  have mD : ∀ q, MeasurableSet (D q) := fun q => by
    refine MeasurableSet.inter (s₁ := {φ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ | ∀ u v, q u v = -q v u})
        (.const _) (MeasurableSet.inter
      (s₁ := {φ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ | ∀ u v : K, ⌊φ u v⌋ ≤ q u v ∧ q u v ≤ ⌈φ u v⌉})
      (s₂ := {φ : (Fin d → ℤ) → (Fin d → ℤ) → ℝ | ∀ u : K, ∑ v : K, (q u v : ℝ) = ∑ v : K, φ u v})
          ?_ ?_)
    · simp only [Set.ofPred_forall]
      exact .iInter fun u => .iInter fun v =>
        (measurableSet_le (ev _ _).floor measurable_const).inter
          (measurableSet_le measurable_const (ev _ _).ceil)
    · simp only [Set.ofPred_forall]
      exact .iInter fun u => measurableSet_eq_fun measurable_const (es u)
  obtain ⟨s, hs, hsB, -⟩ := exists_selector (B := fun q => Gᶜ ∪ D q) (fun q =>
      mG.compl.union (mD q))
    (fun φ => by
      by_cases h : φ ∈ G
      · obtain ⟨ψ, a, b, c⟩ := exists_integral_flow (V := K) (fun u v => φ u v) h.1 h.2
        exact ⟨ψ, Or.inr ⟨a, b, c⟩⟩
      · exact ⟨0, Or.inl h⟩)
  refine ⟨fun φ u v => if h : u ∈ K ∧ v ∈ K then s φ ⟨u, h.1⟩ ⟨v, h.2⟩ else 0, fun u v => ?_,
    fun φ ha hd => ?_⟩
  · by_cases h : u ∈ K ∧ v ∈ K
    · simp only [h, and_self, dite_true]
      exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hs)
    · simp only [h, dite_false]; exact measurable_const
  · have hG : φ ∈ G := ⟨fun u v => ha u v, fun u => by
      obtain ⟨m, hm⟩ := hd u u.2
      exact ⟨m, by rw [← hm, ← Finset.sum_coe_sort K]⟩⟩
    obtain ⟨a, b, c⟩ := (hsB φ).resolve_left fun h => h hG
    refine ⟨fun u hu v hv => ?_, fun u hu v hv => ?_, fun u hu => ?_⟩
    · simp only [hu, hv, and_self, dite_true]; exact a _ _
    · simp only [hu, hv, and_self, dite_true]; exact b ⟨u, hu⟩ ⟨v, hv⟩
    · have := c ⟨u, hu⟩
      rw [← Finset.sum_coe_sort K, ← Finset.sum_coe_sort K, ← this]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [hu, v.2, and_self, dite_true]

end MarksUnger
