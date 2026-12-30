/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib

/-!
# Simplicial vertices

Every nonempty finite chordal graph has a simplicial vertex, a theorem of G. A. Dirac (1961). The
proof uses the usual argument with separators.
-/

@[expose] public section

universe u

namespace KonigSpecialCases

variable {V : Type u} {G : SimpleGraph V}

/-- A graph is chordal if it has no induced cycle of length at least four. -/
def IsChordal (G : SimpleGraph V) : Prop := ∀ n ≥ 4, IsEmpty (SimpleGraph.cycleGraph n ↪g G)

theorem cycle_adj {n : ℕ} {i j : Fin n} (hij : i < j) :
    (SimpleGraph.cycleGraph n).Adj i j ↔ j.1 = i.1 + 1 ∨ (i.1 = 0 ∧ j.1 + 1 = n) := by
  rw [SimpleGraph.cycleGraph_adj']
  have hi := i.2
  have hj := j.2
  have hlt : i.1 < j.1 := hij
  have h1 : (j - i).1 = j.1 - i.1 := by
    rw [Fin.sub_def]
    show (n - i.1 + j.1) % n = _
    rw [show n - i.1 + j.1 = (j.1 - i.1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt
        (by omega)]
  have h2 : (i - j).1 = n - j.1 + i.1 := by
    rw [Fin.sub_def]
    show (n - j.1 + i.1) % n = _
    exact Nat.mod_eq_of_lt (by omega)
  rw [h1, h2]
  omega

/-- An induced path and a vertex adjacent only to its ends form an induced cycle. -/
theorem no_induced_cycle (hG : IsChordal G) (k : ℕ) (hk : 2 ≤ k) (p : ℕ → V) (v : V)
    (hinj : ∀ i j, i < j → j ≤ k → p i ≠ p j)
    (hadj : ∀ i j, i < j → j ≤ k → (G.Adj (p i) (p j) ↔ j = i + 1))
    (hv : ∀ i ≤ k, p i ≠ v) (hva : ∀ i ≤ k, (G.Adj (p i) v ↔ i = 0 ∨ i = k)) : False := by
  let c : Fin (k + 2) → V := fun i => if i.1 ≤ k then p i.1 else v
  have hc : ∀ i j : Fin (k + 2), i < j →
      c i ≠ c j ∧ (G.Adj (c i) (c j) ↔ (SimpleGraph.cycleGraph (k + 2)).Adj i j) := by
    intro i j hij
    have hlt : i.1 < j.1 := hij
    have hj := j.2
    have hci : c i = p i.1 := by
      simp only [c]
      rw [ite_eq_left (by omega)]
    rw [cycle_adj hij, hci]
    by_cases q : j.1 ≤ k
    · have hcj : c j = p j.1 := by
        simp only [c]
        rw [ite_eq_left q]
      rw [hcj, hadj _ _ hlt q]
      exact ⟨hinj _ _ hlt q, by omega⟩
    · have hcj : c j = v := by
        simp only [c]
        rw [ite_eq_right q]
      rw [hcj, hva _ (by omega)]
      exact ⟨hv _ (by omega), by omega⟩
  refine (hG (k + 2) (by omega)).false ⟨⟨c, fun i j he => ?_⟩, fun {i j} => ?_⟩
  · rcases lt_trichotomy i j with q | q | q
    · exact absurd he (hc i j q).1
    · exact q
    · exact absurd he.symm (hc j i q).1
  · show G.Adj (c i) (c j) ↔ _
    rcases lt_trichotomy i j with q | q | q
    · exact (hc i j q).2
    · subst q
      simp
    · rw [G.adj_comm, (hc j i q).2, SimpleGraph.adj_comm]

/-- A path of length `k` from `x` to `y` with its interior in `Z`. -/
def PathThrough (G : SimpleGraph V) (Z : Set V) (x y : V) (k : ℕ) (p : ℕ → V) : Prop :=
  p 0 = x ∧ p k = y ∧ (∀ i < k, G.Adj (p i) (p (i + 1))) ∧ ∀ i, 0 < i → i < k → p i ∈ Z

/-- Two neighbours of `v` joined by a path outside the neighbourhood of `v` are adjacent. -/
theorem adj_of_path (hG : IsChordal G) {Z : Set V} {v x y : V} (hZ : ∀ z ∈ Z, z ≠ v ∧ ¬ G.Adj v z)
    (hx : G.Adj v x) (hy : G.Adj v y) (hxy : x ≠ y) (h : ∃ k p, PathThrough G Z x y k p) :
        G.Adj x y := by
  classical
  by_contra hna
  obtain ⟨p, h0, hk, hadj, hZp⟩ := Nat.find_spec h
  set k := Nat.find h with hkdef
  have hmin : ∀ m < k, ∀ q, ¬ PathThrough G Z x y m q := fun m hm q hq => Nat.find_min h hm ⟨q, hq⟩
  have hk2 : 2 ≤ k := by
    by_contra q
    have : k = 0 ∨ k = 1 := by omega
    rcases this with e | e
    · exact hxy (by rw [← h0, ← hk, e])
    · have := hadj 0 (by omega)
      rw [h0, show (0 + 1 : ℕ) = k by omega, hk] at this
      exact hna this
  refine no_induced_cycle hG k hk2 p v (fun i j hij hj he => ?_)
      (fun i j hij hj => ⟨fun ha => ?_, ?_⟩)
    (fun i hi => ?_) (fun i hi => ?_)
  · -- a repetition gives a shorter path
    refine hmin (k - (j - i)) (by omega) (fun t => if t ≤ i then p t else p (t + (j - i)))
      ⟨by simp [h0], ?_, fun t ht => ?_, fun t h1 h2 => ?_⟩
    · show (if k - (j - i) ≤ i then _ else _) = y
      split_ifs with q
      · rw [show k - (j - i) = i by omega, he, show j = k by omega, hk]
      · rw [show k - (j - i) + (j - i) = k by omega, hk]
    · show G.Adj (if t ≤ i then _ else _) (if t + 1 ≤ i then _ else _)
      split_ifs with q1 q2 q2
      · exact hadj t (by omega)
      · rw [show t = i by omega, he, show i + 1 + (j - i) = j + 1 by omega]
        exact hadj j (by omega)
      · omega
      · rw [show t + 1 + (j - i) = t + (j - i) + 1 by omega]
        exact hadj _ (by omega)
    · show (if t ≤ i then _ else _) ∈ Z
      split_ifs with q
      · exact hZp t h1 (by omega)
      · exact hZp _ (by omega) (by omega)
  · -- a chord gives a shorter path
    by_contra hne
    refine hmin (k - (j - i - 1)) (by omega) (fun t => if t ≤ i then p t else p (t + (j - i - 1)))
      ⟨by simp [h0], ?_, fun t ht => ?_, fun t h1 h2 => ?_⟩
    · show (if k - (j - i - 1) ≤ i then _ else _) = y
      rw [ite_eq_right (by omega), show k - (j - i - 1) + (j - i - 1) = k by omega, hk]
    · show G.Adj (if t ≤ i then _ else _) (if t + 1 ≤ i then _ else _)
      split_ifs with q1 q2 q2
      · exact hadj t (by omega)
      · rw [show t = i by omega, show i + 1 + (j - i - 1) = j by omega]
        exact ha
      · omega
      · rw [show t + 1 + (j - i - 1) = t + (j - i - 1) + 1 by omega]
        exact hadj _ (by omega)
    · show (if t ≤ i then _ else _) ∈ Z
      split_ifs with q
      · exact hZp t h1 (by omega)
      · exact hZp _ (by omega) (by omega)
  · rintro rfl
    exact hadj i (by omega)
  · intro he
    rcases Nat.eq_zero_or_pos i with q | q
    · exact hx.ne (by rw [← h0, ← q, he])
    · rcases hi.eq_or_lt with r | r
      · exact hy.ne (by rw [← hk, ← r, he])
      · exact (hZ _ (hZp i q r)).1 he
  · constructor
    · intro ha
      by_contra q
      push Not at q
      exact (hZ _ (hZp i (by omega) (by omega))).2 ha.symm
    · rintro (q | q)
      · rw [q, h0]
        exact hx.symm
      · rw [q, hk]
        exact hy.symm

/-- `s` is simplicial in `G[W]`. -/
def IsSimplicial (G : SimpleGraph V) (W : Finset V) (s : V) : Prop :=
  ∀ a ∈ W, ∀ b ∈ W, G.Adj s a → G.Adj s b → a ≠ b → G.Adj a b

theorem exists_simplicial (hG : IsChordal G) (W : Finset V) :
    (W.Nonempty → ∃ s ∈ W, IsSimplicial G W s) ∧
    ∀ v ∈ W, (∃ w ∈ W, w ≠ v ∧ ¬ G.Adj v w) → ∃ s ∈ W, s ≠ v ∧ ¬ G.Adj v s ∧
        IsSimplicial G W s := by
  classical
  induction W using Finset.strongInduction with
  | H W ih =>
  have second : ∀ v ∈ W, (∃ w ∈ W, w ≠ v ∧ ¬ G.Adj v w) →
      ∃ s ∈ W, s ≠ v ∧ ¬ G.Adj v s ∧ IsSimplicial G W s := by
    rintro v hv ⟨w, hw, hwv, hwa⟩
    let Z : Set V := {z | z ∈ W ∧ z ≠ v ∧ ¬ G.Adj v z}
    let R : V → V → Prop := fun a b => b ∈ Z ∧ G.Adj a b
    let C : Finset V := W.filter fun c => Relation.ReflTransGen R w c
    have hCZ : ∀ c, Relation.ReflTransGen R w c → c ∈ Z := by
      intro c hc
      rcases Relation.ReflTransGen.cases_tail hc with e | ⟨b, -, hb⟩
      · exact e ▸ ⟨hw, hwv, hwa⟩
      · exact hb.1
    have hC : ∀ c, c ∈ C ↔ Relation.ReflTransGen R w c := fun c =>
      ⟨fun q => (Finset.mem_filter.1 q).2, fun q => Finset.mem_filter.2 ⟨(hCZ c q).1, q⟩⟩
    let B : Finset V := W.filter fun b => G.Adj v b ∧ ∃ c ∈ C, G.Adj b c
    have hB : ∀ b, b ∈ B ↔ b ∈ W ∧ G.Adj v b ∧ ∃ c ∈ C, G.Adj b c := fun b => Finset.mem_filter
    -- paths inside the component
    have hpath : ∀ x, ∀ c, Relation.ReflTransGen R w c → (∃ k p, PathThrough G Z x c k p ∧ 0 < k) →
        ∀ d, Relation.ReflTransGen R w d → ∃ k p, PathThrough G Z x d k p ∧ 0 < k := by
      have ext : ∀ x c d k p, PathThrough G Z x c k p → 0 < k → c ∈ Z → G.Adj c d →
          ∃ p', PathThrough G Z x d (k + 1) p' := by
        rintro x c d k p ⟨h0, h1, h2, h3⟩ hk hc hcd
        refine ⟨fun t => if t ≤ k then p t else d, by simp [h0], by simp, fun i hi => ?_,
          fun i h4 h5 => ?_⟩
        · show G.Adj (if i ≤ k then _ else _) (if i + 1 ≤ k then _ else _)
          rw [ite_eq_left (by omega)]
          split_ifs with q
          · exact h2 i (by omega)
          · rw [show i = k by omega, h1]
            exact hcd
        · show (if i ≤ k then _ else _) ∈ Z
          rw [ite_eq_left (by omega)]
          rcases (show i ≤ k by omega).eq_or_lt with q | q
          · rw [q, h1]
            exact hc
          · exact h3 i h4 q
      intro x c hc hcam
      -- first to `w`, then from `w` to `d`
      have hw' : ∃ k p, PathThrough G Z x w k p ∧ 0 < k := by
        clear * - hc hcam ext hCZ hw hwv hwa
        induction hc with
        | refl => exact hcam
        | @tail b c hb hbc ih =>
          obtain ⟨k, p, hp, hk⟩ := hcam
          obtain ⟨p', hp'⟩ := ext x c b k p hp hk hbc.1 hbc.2.symm
          exact ih ⟨k + 1, p', hp', by omega⟩
      intro d hd
      induction hd with
      | refl => exact hw'
      | @tail b d hb hbd ih =>
        obtain ⟨k, p, hp, hk⟩ := ih
        obtain ⟨p', hp'⟩ := ext x b d k p hp hk (hCZ b hb) hbd.2
        exact ⟨k + 1, p', hp', by omega⟩
    have hBc : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y := by
      intro x hx y hy hxy
      obtain ⟨-, hvx, c, hc, hxc⟩ := (hB x).1 hx
      obtain ⟨-, hvy, d, hd, hyd⟩ := (hB y).1 hy
      refine adj_of_path hG (Z := Z) (fun z hz => hz.2) hvx hvy hxy ?_
      obtain ⟨k, p, ⟨h0, h1, h2, h3⟩, hk⟩ := hpath x c ((hC c).1 hc)
        ⟨1, fun t => if t = 0 then x else c, ⟨by simp, by simp, fun i hi => by
          rw [show i = 0 by omega]
          simpa using hxc, fun i h1 h2 => by omega⟩, by omega⟩ d ((hC d).1 hd)
      refine ⟨k + 1, fun t => if t ≤ k then p t else y, by simp [h0], by simp, fun i hi => ?_,
        fun i h4 h5 => ?_⟩
      · show G.Adj (if i ≤ k then _ else _) (if i + 1 ≤ k then _ else _)
        rw [ite_eq_left (by omega)]
        split_ifs with q
        · exact h2 i (by omega)
        · rw [show i = k by omega, h1]
          exact hyd.symm
      · show (if i ≤ k then _ else _) ∈ Z
        rw [ite_eq_left (by omega)]
        rcases (show i ≤ k by omega).eq_or_lt with q | q
        · rw [q, h1]
          exact hCZ d ((hC d).1 hd)
        · exact h3 i h4 q
    have hCW : ∀ c ∈ C, c ∈ W := fun c hc => (hCZ c ((hC c).1 hc)).1
    have hvC : v ∉ C := fun q => (hCZ v ((hC v).1 q)).2.1 rfl
    have hvB : v ∉ B := fun q => ((hB v).1 q).2.1.ne rfl
    have hW1 : C ∪ B ⊂ W := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨?_, fun e => ?_⟩
      · exact Finset.union_subset hCW fun b hb => ((hB b).1 hb).1
      · rw [← e] at hv
        exact (Finset.mem_union.1 hv).elim hvC hvB
    have hC1 : C ⊂ W := Finset.ssubset_of_subset_of_ssubset Finset.subset_union_left hW1
    have hnb : ∀ s ∈ C, ∀ a ∈ W, G.Adj s a → a ∈ C ∪ B := by
      intro s hs a ha hsa
      have hsZ := hCZ s ((hC s).1 hs)
      by_cases hva : G.Adj v a
      · exact Finset.mem_union_right _ ((hB a).2 ⟨ha, hva, s, hs, hsa.symm⟩)
      · refine Finset.mem_union_left _ ((hC a).2 (((hC s).1 hs).tail ⟨⟨ha, ?_, hva⟩, hsa⟩))
        rintro rfl
        exact hsZ.2.2 hsa.symm
    have lift : ∀ s ∈ C, IsSimplicial G (C ∪ B) s → ∃ s ∈ W, s ≠ v ∧ ¬ G.Adj v s ∧
        IsSimplicial G W s := by
      intro s hs hsi
      have hsZ := hCZ s ((hC s).1 hs)
      exact ⟨s, hsZ.1, hsZ.2.1, hsZ.2.2, fun a ha b hb h1 h2 =>
        hsi a (hnb s hs a ha h1) b (hnb s hs b hb h2) h1 h2⟩
    by_cases hu : ∃ u ∈ B, ∃ u' ∈ C ∪ B, u' ≠ u ∧ ¬ G.Adj u u'
    · obtain ⟨u, hu, hu'⟩ := hu
      obtain ⟨s, hs, hsu, hsa, hsi⟩ := (ih _ hW1).2 u (Finset.mem_union_right _ hu) hu'
      rcases Finset.mem_union.1 hs with hs | hs
      · exact lift s hs hsi
      · exact absurd (hBc u hu s hs hsu.symm) hsa
    · push Not at hu
      obtain ⟨s, hs, hsi⟩ := (ih C hC1).1 ⟨w, (hC w).2 .refl⟩
      refine lift s hs fun a ha b hb h1 h2 hab => ?_
      rcases Finset.mem_union.1 ha with ha' | ha'
      · rcases Finset.mem_union.1 hb with hb' | hb'
        · exact hsi a ha' b hb' h1 h2 hab
        · exact (hu b hb' a ha hab).symm
      · exact hu a ha' b hb hab.symm
  refine ⟨fun ⟨x, hx⟩ => ?_, second⟩
  by_cases h : ∃ v ∈ W, ∃ w ∈ W, w ≠ v ∧ ¬ G.Adj v w
  · obtain ⟨v, hv, hw⟩ := h
    obtain ⟨s, hs, -, -, hsi⟩ := second v hv hw
    exact ⟨s, hs, hsi⟩
  · push Not at h
    exact ⟨x, hx, fun a ha b hb _ _ hab => h a ha b hb hab.symm⟩

end KonigSpecialCases
