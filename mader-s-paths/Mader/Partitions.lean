/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mader.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Trimming, the easy inequality and the degenerate cases
-/

@[expose] public section

namespace SimpleGraph
variable {V ι : Type*} {G : SimpleGraph V} {s : V → Option ι} {m : ℕ}

/-! ### Trimming -/

/-- Every `S`-path contains one with no terminal in its interior. -/
theorem SPath.exists_strict (P : G.SPath s) :
    ∃ Q : G.SPath s, Q.Strict ∧ (∀ v ∈ Q.walk.support, v ∈ P.walk.support) ∧
      ∀ d ∈ Q.walk.darts, d ∈ P.walk.darts := by
  classical
  induction hn : P.walk.length using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    by_cases hP : P.Strict
    · exact ⟨P, hP, fun _ h => h, fun _ h => h⟩
    · unfold SPath.Strict at hP
      push Not at hP
      obtain ⟨c, hc, hsc, hca, hcb⟩ := hP
      by_cases h : s P.a = s c
      · let P' : G.SPath s := ⟨c, P.b, P.walk.dropUntil c hc, P.isPath.dropUntil hc, hsc, P.hb,
          fun e => P.ne (h.trans e)⟩
        obtain ⟨Q, h1, h2, h3⟩ := ih P'.walk.length
          (hn ▸ Walk.length_dropUntil_lt_length hc hca) P' rfl
        exact ⟨Q, h1, fun v hv => P.walk.support_dropUntil_subset_support hc (h2 v hv),
          fun d hd => P.walk.darts_dropUntil_subset_darts hc (h3 d hd)⟩
      · let P' : G.SPath s := ⟨P.a, c, P.walk.takeUntil c hc, P.isPath.takeUntil hc, P.ha, hsc, h⟩
        obtain ⟨Q, h1, h2, h3⟩ := ih P'.walk.length
          (hn ▸ Walk.length_takeUntil_lt_length hc hcb) P' rfl
        exact ⟨Q, h1, fun v hv => P.walk.support_takeUntil_subset_support hc (h2 v hv),
          fun d hd => P.walk.darts_takeUntil_subset_darts hc (h3 d hd)⟩

/-- A packing can be trimmed path by path. -/
theorem IsPacking.exists_strict {P : Fin m → G.SPath s} (hP : IsPacking P) :
    ∃ Q : Fin m → G.SPath s, IsPacking Q ∧ (∀ j, (Q j).Strict) ∧
      ∀ j, ∀ v ∈ (Q j).walk.support, v ∈ (P j).walk.support := by
  choose Q h1 h2 _ using fun j => (P j).exists_strict
  exact ⟨Q, fun i j hij v hi hj => hP i j hij (h2 i v hi) (h2 j v hj), h1, h2⟩

/-- Admissibility can be tested on the paths with no terminal in their interior. -/
theorem maderPartition_iff_strict {U : V → ℕ} :
    G.MaderPartition s U ↔ ∀ P : G.SPath s, P.Strict →
      (∀ v ∈ P.walk.support, U v ≠ 0) → ∃ d ∈ P.walk.darts, U d.fst = U d.snd := by
  refine ⟨fun h P _ => h P, fun h P hP => ?_⟩
  obtain ⟨Q, h1, h2, h3⟩ := P.exists_strict
  obtain ⟨d, hd, e⟩ := h Q h1 fun v hv => hP v (h2 v hv)
  exact ⟨d, h3 d hd, e⟩

/-! ### The easy inequality -/

private theorem exists_mem_maderB {U : V → ℕ} {i : ℕ} {a c : V} (p : G.Walk a c) (hc : U c = i)
    (h0 : ∀ v ∈ p.support, U v ≠ 0)
    (ha : (s a).isSome ∨ ∃ w, G.Adj a w ∧ U w ≠ 0 ∧ U w ≠ i) :
    ∃ z ∈ p.support, z ∈ G.maderB s U i := by
  induction p with
  | nil => exact ⟨_, by simp, hc, ha⟩
  | @cons a b c hab p ih =>
    by_cases h : U a = i
    · exact ⟨a, by simp, h, ha⟩
    · obtain ⟨z, hz, hB⟩ := ih hc (fun v hv => h0 v (by simp [hv]))
        (Or.inr ⟨a, hab.symm, h0 a (by simp), h⟩)
      exact ⟨z, by simp [hz], hB⟩

private theorem exists_split {a b : V} (p : G.Walk a b) (d : G.Dart) (hd : d ∈ p.darts) :
    ∃ (q : G.Walk a d.fst) (r : G.Walk d.snd b), p.support = q.support ++ r.support := by
  induction p with
  | nil => simp at hd
  | cons h p ih =>
    rw [Walk.darts_cons, List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact ⟨.nil, p, by simp⟩
    · obtain ⟨q, r, e⟩ := ih hd
      exact ⟨.cons h q, r, by simp [e]⟩

/-- A path that avoids `U₀` and uses an edge inside `Uᵢ` contains two vertices of `Bᵢ`. -/
private theorem two_mem_maderB {U : V → ℕ} (P : G.SPath s) (h0 : ∀ v ∈ P.walk.support, U v ≠ 0)
    {d : G.Dart} (hd : d ∈ P.walk.darts) (e : U d.fst = U d.snd) :
    ∃ y z, y ≠ z ∧ y ∈ P.walk.support ∧ z ∈ P.walk.support ∧
      y ∈ G.maderB s U (U d.fst) ∧ z ∈ G.maderB s U (U d.fst) := by
  obtain ⟨q, r, hqr⟩ := exists_split P.walk d hd
  have hn : (q.support ++ r.support).Nodup := hqr ▸ P.isPath.support_nodup
  obtain ⟨y, hy, hyB⟩ := exists_mem_maderB (s := s) q rfl
    (fun v hv => h0 v (by simp [hqr, hv])) (Or.inl P.ha)
  obtain ⟨z, hz, hzB⟩ := exists_mem_maderB (s := s) r.reverse e.symm
    (fun v hv => h0 v (by rw [hqr]; simp at hv; simp [hv])) (Or.inl P.hb)
  rw [Walk.support_reverse, List.mem_reverse] at hz
  exact ⟨y, z, fun h => (List.nodup_append.1 hn).2.2 y hy z hz h, by simp [hqr, hy],
    by simp [hqr, hz], hyB, hzB⟩

/-- The size of a packing is at most the value of any admissible partition. -/
theorem IsPacking.le_maderValue [Fintype V] {P : Fin m → G.SPath s} (hP : IsPacking P)
    {U : V → ℕ} (hU : G.MaderPartition s U) : m ≤ G.maderValue s U := by
  classical
  have key : ∀ j, ∃ i, (i = 0 ∧ ∃ v ∈ (P j).walk.support, U v = 0) ∨
      (i ≠ 0 ∧ i ∈ Finset.univ.image U ∧ ∃ y z, y ≠ z ∧ y ∈ (P j).walk.support ∧
        z ∈ (P j).walk.support ∧ y ∈ G.maderB s U i ∧ z ∈ G.maderB s U i) := by
    intro j
    by_cases h : ∀ v ∈ (P j).walk.support, U v ≠ 0
    · obtain ⟨d, hd, e⟩ := hU (P j) h
      exact ⟨U d.fst, Or.inr ⟨h _ ((P j).walk.dart_fst_mem_support_of_mem_darts hd), by simp,
        two_mem_maderB (P j) h hd e⟩⟩
    · push Not at h
      exact ⟨0, Or.inl ⟨rfl, h⟩⟩
  choose κ hκ using key
  have eqj : ∀ {i j v}, v ∈ (P i).walk.support → v ∈ (P j).walk.support → i = j := by
    intro i j v hi hj
    by_contra hij
    exact hP i j hij hi hj
  have hmaps : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      κ j ∈ insert 0 ((Finset.univ.image U).erase 0) := by
    intro j _
    rcases hκ j with ⟨h, _⟩ | ⟨h, h', _⟩
    · simp [h]
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨h, h'⟩)
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.card_univ, Fintype.card_fin, Finset.sum_insert (by simp)] at hcard
  rw [hcard, maderValue]
  refine Nat.add_le_add ?_ (Finset.sum_le_sum fun i hi => ?_)
  · have h : ∀ j : Fin m, ∃ v, κ j = 0 → v ∈ (P j).walk.support ∧ U v = 0 := by
      intro j
      rcases hκ j with ⟨_, v, hv⟩ | ⟨h, _⟩
      · exact ⟨v, fun _ => hv⟩
      · exact ⟨(P j).a, fun h' => absurd h' h⟩
    choose f hf using h
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn f (fun j hj => (hf j (by simpa using hj)).2) ?_
      (Set.toFinite _)
    intro j hj k hk e
    exact eqj (hf j (by simpa using hj)).1 (e ▸ (hf k (by simpa using hk)).1)
  · have hi0 : i ≠ 0 := (Finset.mem_erase.1 hi).1
    have h : ∀ j : Fin m, ∃ g : Bool → V, κ j = i → g.Injective ∧
        ∀ b, g b ∈ (P j).walk.support ∧ g b ∈ G.maderB s U i := by
      intro j
      by_cases hj : κ j = i
      · rcases hκ j with ⟨h, _⟩ | ⟨_, _, y, z, hyz, hy, hz, hyB, hzB⟩
        · exact absurd (hj ▸ h) hi0
        · refine ⟨fun b => if b then y else z, fun _ => ⟨?_, ?_⟩⟩
          · intro b c
            cases b <;> cases c <;> simp [hyz, hyz.symm]
          · rw [hj] at hyB hzB
            intro b
            cases b <;> simp [*]
      · exact ⟨fun _ => (P j).a, fun h' => absurd h' hj⟩
    choose g hg using h
    rw [Nat.le_div_iff_mul_le two_pos]
    have : (Finset.univ.filter fun j => κ j = i).card * 2 =
        (((Finset.univ.filter fun j => κ j = i) ×ˢ (Finset.univ : Finset Bool) :
          Finset (Fin m × Bool)) : Set (Fin m × Bool)).ncard := by
      rw [Set.ncard_coe_finset, Finset.card_product]; simp
    rw [this]
    refine Set.ncard_le_ncard_of_injOn (fun x => g x.1 x.2) ?_ ?_ (Set.toFinite _)
    · intro x hx
      exact ((hg x.1 (by simpa using hx)).2 x.2).2
    · rintro ⟨j, b⟩ hj ⟨k, c⟩ hk e
      have hj' : κ j = i := by simpa using hj
      have hk' : κ k = i := by simpa using hk
      have e' : g j b = g k c := e
      obtain rfl : j = k := eqj ((hg j hj').2 b).1 (e' ▸ ((hg k hk').2 c).1)
      rw [(hg j hj').1 e']

/-! ### Degenerate cases -/

/-- The partition with `U₀ = V` is admissible. -/
theorem maderPartition_zero : G.MaderPartition s (fun _ => 0) :=
  fun P h => absurd rfl (h P.a (by simp))

/-- If there are no `S`-paths, some admissible partition has value `0`. -/
theorem exists_maderValue_eq_zero [Fintype V] (h : IsEmpty (G.SPath s)) :
    ∃ U : V → ℕ, G.MaderPartition s U ∧ G.maderValue s U = 0 := by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat V
  refine ⟨fun v => e v + 1, fun P => h.elim P, ?_⟩
  have h1 : ∀ i, (G.maderB s (fun v => e v + 1) i).ncard / 2 = 0 := by
    intro i
    refine Nat.div_eq_of_lt (Nat.lt_succ_of_le ?_)
    rw [Set.ncard_le_one (Set.toFinite _)]
    intro a ha b hb
    exact he (Nat.succ_injective (ha.1.trans hb.1.symm))
  simp [maderValue, h1]

/-- If all terminals are in one class, there are no `S`-paths. -/
theorem isEmpty_sPath_of_one_class (h : ∀ v w, (s v).isSome → (s w).isSome → s v = s w) :
    IsEmpty (G.SPath s) :=
  ⟨fun P => P.ne (h _ _ P.ha P.hb)⟩

end SimpleGraph
