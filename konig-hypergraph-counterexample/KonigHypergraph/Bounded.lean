/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import KonigHypergraph.Counterexample

/-!
# Hyperedges with at most three vertices

The hypergraph `H₁` of L. Hollom and B. Randall Shaw, *Counterexamples to conjectures on strong
maximality and minimality*, Electron. J. Combin. 33(2) (2026), P2.11, Sections 2 and 3.1, satisfies
the hypothesis of Conjecture 6.3 and does not have the Kőnig property.

Each hyperedge `e = {v_0 < … < v_{k-1}}` of the hypergraph of Ahlswede and Khachatrian is replaced
by a gadget with private vertices `L e j`, `R e j` for `j + 1 < k`. Its edges are the inner edges
`{L e j, R e j}` and the outer edges `{v_j, L e j, R e (j - 1)}`, without `R` if `j = 0` and without
`L` if `j = k - 1`. In the article, `L e j` is `v_{j+1}⁺` and `R e j` is `v_{j+2}⁻`.
-/

@[expose] public section

namespace GollinHeuer

open Vtx

theorem mem_edges1 {E : Set Vtx} : E ∈ H1.edgeSet ↔ ∃ e, IsAK e ∧
    ((∃ j, j + 1 < e.card ∧ E = inner e j) ∨ ∃ j, j < e.card ∧ E = outer e j) := Iff.rfl

theorem enum_mem {s : Finset ℕ+} {j : ℕ} (h : j < s.card) : enum s j ∈ s := by
  rw [enum, dite_eq_left h]; exact s.orderEmbOfFin_mem rfl _

theorem enum_inj {s : Finset ℕ+} {i j : ℕ} (hi : i < s.card) (hj : j < s.card)
    (h : enum s i = enum s j) : i = j := by
  rw [enum, enum, dite_eq_left hi, dite_eq_left hj] at h
  simpa using (s.orderEmbOfFin rfl).injective h

theorem exists_enum {s : Finset ℕ+} {v : ℕ+} (h : v ∈ s) : ∃ j < s.card, enum s j = v := by
  have : v ∈ Set.range (s.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact h
  obtain ⟨j, hj⟩ := this
  exact ⟨j, j.2, by rw [enum, dite_eq_left j.2]; exact hj⟩

theorem enum_zero {s : Finset ℕ+} (h : s.Nonempty) : enum s 0 = s.min' h := by
  rw [enum, dite_eq_left (Finset.card_pos.mpr h)]
  exact Finset.orderEmbOfFin_zero rfl _

@[simp] theorem base_mem_inner {e : Finset ℕ+} {j : ℕ} {v : ℕ+} : ¬ base v ∈ inner e j := by
  simp [inner]
@[simp] theorem L_mem_inner {e f : Finset ℕ+} {i j : ℕ} :
    L f i ∈ inner e j ↔ f = e ∧ i = j := by simp [inner]
@[simp] theorem R_mem_inner {e f : Finset ℕ+} {i j : ℕ} :
    R f i ∈ inner e j ↔ f = e ∧ i = j := by simp [inner]
@[simp] theorem base_mem_outer {e : Finset ℕ+} {j : ℕ} {v : ℕ+} :
    base v ∈ outer e j ↔ v = enum e j := by simp [outer]
@[simp] theorem L_mem_outer {e f : Finset ℕ+} {i j : ℕ} :
    L f i ∈ outer e j ↔ j + 1 < e.card ∧ f = e ∧ i = j := by simp [outer]
@[simp] theorem R_mem_outer {e f : Finset ℕ+} {i j : ℕ} :
    R f i ∈ outer e j ↔ i + 1 = j ∧ f = e := by
  simp only [outer, Set.mem_ofPred_eq, reduceCtorEq, and_false, false_or, R.injEq]
  constructor
  · rintro ⟨i', h, rfl, rfl⟩; exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩; exact ⟨i, h, rfl, rfl⟩

/-- Every hyperedge of `H₁` is finite and nonempty, and has at most three vertices. -/
theorem H1_edge {E : Set Vtx} (hE : E ∈ H1.edgeSet) :
    E.Finite ∧ E.Nonempty ∧ E.ncard ≤ 3 := by
  obtain ⟨e, -, ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩⟩ := mem_edges1.mp hE
  · exact ⟨(Set.finite_singleton _).insert _, ⟨L e j, by simp⟩,
      (Set.ncard_insert_le _ _).trans (by simp)⟩
  · have hsub : outer e j ⊆ {base (enum e j), L e j, R e (j - 1)} := by
      rintro x (rfl | ⟨-, rfl⟩ | ⟨i, rfl, rfl⟩) <;> simp
    have hfin : ({base (enum e j), L e j, R e (j - 1)} : Set Vtx).Finite := Set.toFinite _
    refine ⟨hfin.subset hsub, ⟨base (enum e j), by simp⟩, (Set.ncard_le_ncard hsub hfin).trans ?_⟩
    refine (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ?_)
    exact (Set.ncard_insert_le _ _).trans (by simp)

/-! ### The hypothesis of Conjecture 6.3 holds -/

/-- The set `{i} ∪ B_i`, where `B_i` has `i - 1` elements, all larger than `n`. -/
def gadgetBlock (n : ℕ) (i : ℕ+) : Finset ℕ+ :=
  insert i ((Finset.range ((i : ℕ) - 1)).image (pad n i))

theorem mem_gadgetBlock {n : ℕ} {i x : ℕ+} (h : x ∈ gadgetBlock n i) :
    x = i ∨ ∃ j, x = pad n i j := by
  simp only [gadgetBlock, Finset.mem_insert, Finset.mem_image] at h
  obtain h | ⟨j, -, h⟩ := h
  · exact Or.inl h
  · exact Or.inr ⟨j, h.symm⟩

theorem gadgetBlock_min {n : ℕ} {i : ℕ+} (hi : (i : ℕ) ≤ n) (h : (gadgetBlock n i).Nonempty) :
    (gadgetBlock n i).min' h = i := by
  refine le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _)) ?_
  refine Finset.le_min' _ _ _ fun x hx => ?_
  obtain rfl | ⟨j, rfl⟩ := mem_gadgetBlock hx
  · exact le_rfl
  · exact ((PNat.coe_lt_coe _ _).mp (hi.trans_lt (lt_pad n i j))).le

theorem gadgetBlock_isAK {n : ℕ} {i : ℕ+} (hi : (i : ℕ) ≤ n) : IsAK (gadgetBlock n i) := by
  have hne : (gadgetBlock n i).Nonempty := ⟨i, Finset.mem_insert_self _ _⟩
  refine ⟨hne, ?_⟩
  rw [gadgetBlock_min hi hne, gadgetBlock, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective, Finset.card_range]
  · have := i.pos; omega
  · exact fun _ _ h => (pad_inj h).2
  · intro h
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
    have := lt_pad n i j
    rw [hj] at this; omega

theorem gadgetBlock_disj {n : ℕ} {i i' x : ℕ+} (hi : (i : ℕ) ≤ n) (hi' : (i' : ℕ) ≤ n)
    (hx : x ∈ gadgetBlock n i) (hx' : x ∈ gadgetBlock n i') : i = i' := by
  obtain h | ⟨j, h⟩ := mem_gadgetBlock hx <;> obtain h' | ⟨j', h'⟩ := mem_gadgetBlock hx'
  · exact h.symm.trans h'
  · have := lt_pad n i' j'; rw [← h', h] at this; omega
  · have := lt_pad n i j; rw [← h, h'] at this; omega
  · exact (pad_inj (h.symm.trans h')).1

/-- The edges of the gadget of `e`. -/
def gadget (e : Finset ℕ+) : Set (Set Vtx) :=
  {E | (∃ j, j + 1 < e.card ∧ E = inner e j) ∨ ∃ j, j < e.card ∧ E = outer e j}

theorem gadget_finite (e : Finset ℕ+) : (gadget e).Finite := by
  refine (((Set.finite_Iio e.card).image (inner e)).union
    ((Set.finite_Iio e.card).image (outer e))).subset ?_
  rintro E (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
  · exact Or.inl ⟨j, by simp only [Set.mem_Iio]; omega, rfl⟩
  · exact Or.inr ⟨j, hj, rfl⟩

theorem H1_premise : Premise63 H1 := by
  classical
  intro F hF hfin
  -- `T`: the sets `e` whose gadgets contain a member of `F`.
  choose! g hgAK hg using fun E (hE : E ∈ F) => mem_edges1.mp (hF hE)
  let T : Set (Finset ℕ+) := g '' F
  have hTfin : T.Finite := hfin.image g
  have hTAK : ∀ e ∈ T, IsAK e := by rintro _ ⟨E, hE, rfl⟩; exact hgAK E hE
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ e ∈ T, ∀ v ∈ e, (v : ℕ) ≤ n := by
    obtain ⟨n, hn⟩ := ((hTfin.biUnion fun e _ => e.finite_toSet).image PNat.val).bddAbove
    exact ⟨n, fun e he v hv => hn ⟨v, Set.mem_biUnion he hv, rfl⟩⟩
  let S : Set (Finset ℕ+) := gadgetBlock n '' {i | (i : ℕ) ≤ n}
  let G := T ∪ S
  have hGAK : ∀ e ∈ G, IsAK e := by
    rintro e (he | ⟨i, hi, rfl⟩)
    · exact hTAK e he
    · exact gadgetBlock_isAK hi
  -- For `e` in `G`, the base vertex 0 is `≤ n`; for `e` in `S`, it is the only one.
  have hzero : ∀ e ∈ G, ((enum e 0 : ℕ+) : ℕ) ≤ n := by
    rintro e (he | ⟨i, hi, rfl⟩)
    · exact hn e he _ (enum_mem (Finset.card_pos.mpr (hTAK e he).choose))
    · rw [enum_zero (gadgetBlock_isAK hi).choose, gadgetBlock_min hi]; exact hi
  have hsucc : ∀ e ∈ S, ∀ j, j + 1 < e.card → ¬ ((enum e (j + 1) : ℕ+) : ℕ) ≤ n := by
    rintro _ ⟨i, hi, rfl⟩ j hj hle
    have h0 : enum (gadgetBlock n i) 0 = i := by
      rw [enum_zero (gadgetBlock_isAK hi).choose, gadgetBlock_min hi]
    obtain h | ⟨j', h⟩ := mem_gadgetBlock (enum_mem hj)
    · have := enum_inj hj (by omega) (h.trans h0.symm); omega
    · have := lt_pad n i j'; rw [← h] at this; omega
  let F' : Set (Set Vtx) := ⋃ e ∈ G, gadget e
  have hF' : F' ⊆ H1.edgeSet := by
    intro E hE
    obtain ⟨e, he, hE⟩ := Set.mem_iUnion₂.mp hE
    exact mem_edges1.mpr ⟨e, hGAK e he, hE⟩
  let M : Set (Set Vtx) :=
    {E | (∃ e ∈ G \ S, ∃ j, j + 1 < e.card ∧ E = inner e j) ∨
      ∃ e ∈ S, ∃ j, j < e.card ∧ E = outer e j}
  let A : Set Vtx :=
    {x | (∃ v : ℕ+, (v : ℕ) ≤ n ∧ x = base v) ∨ ∃ e ∈ G, ∃ j, j + 1 < e.card ∧ x = R e j}
  have hAb : ∀ v, base v ∈ A ↔ (v : ℕ) ≤ n := by intro v; simp [A]
  have hAL : ∀ e j, L e j ∉ A := by intro e j; simp [A]
  have hAR : ∀ e j, R e j ∈ A ↔ e ∈ G ∧ j + 1 < e.card := by
    intro e j; simp only [A, Set.mem_ofPred_eq, reduceCtorEq, and_false, exists_false, false_or,
      R.injEq]
    constructor
    · rintro ⟨e', he', j', hj', rfl, rfl⟩; exact ⟨he', hj'⟩
    · rintro ⟨he, hj⟩; exact ⟨e, he, j, hj, rfl, rfl⟩
  have hMF : M ⊆ F' := by
    rintro E (⟨e, he, j, hj, rfl⟩ | ⟨e, he, j, hj, rfl⟩)
    · exact Set.mem_biUnion he.1 (Or.inl ⟨j, hj, rfl⟩)
    · exact Set.mem_biUnion (Or.inr he) (Or.inr ⟨j, hj, rfl⟩)
  have hAM : A ⊆ ⋃₀ M := by
    rintro x (⟨v, hv, rfl⟩ | ⟨e, he, j, hj, rfl⟩)
    · refine ⟨outer (gadgetBlock n v) 0, Or.inr ⟨_, ⟨v, hv, rfl⟩, 0,
        Finset.card_pos.mpr (gadgetBlock_isAK hv).choose, rfl⟩, ?_⟩
      rw [base_mem_outer, enum_zero (gadgetBlock_isAK hv).choose, gadgetBlock_min hv]
    · by_cases heS : e ∈ S
      · exact ⟨outer e (j + 1), Or.inr ⟨e, heS, j + 1, hj, rfl⟩, by simp⟩
      · exact ⟨inner e j, Or.inl ⟨e, ⟨he, heS⟩, j, hj, rfl⟩, by simp⟩
  refine ⟨F', hF', (hTfin.union ((finite_le n).image _)).biUnion fun e _ => gadget_finite e,
    fun E hE => Set.mem_biUnion (Or.inl ⟨E, hE, rfl⟩) (hg E hE), M, A, ⟨hMF, ?_⟩, ⟨?_, ?_⟩, hAM, ?_⟩
  · -- `M` is a matching
    intro E hE E' hE' hne
    rw [Set.disjoint_left]
    intro x hx hx'
    apply hne
    obtain ⟨e, he, j, hj, rfl⟩ | ⟨e, he, j, hj, rfl⟩ := hE <;>
      obtain ⟨e', he', j', hj', rfl⟩ | ⟨e', he', j', hj', rfl⟩ := hE' <;>
      rcases x with v | ⟨f, i⟩ | ⟨f, i⟩ <;> simp at hx hx'
    · rw [← hx.1, ← hx'.1, ← hx.2, ← hx'.2]
    · rw [← hx.1, ← hx'.1, ← hx.2, ← hx'.2]
    · exact absurd (hx.1 ▸ hx'.2.1 ▸ he') he.2
    · exact absurd (hx.1 ▸ hx'.2 ▸ he') he.2
    · exact absurd (hx'.1 ▸ hx.2.1 ▸ he) he'.2
    · exact absurd (hx'.1 ▸ hx.2 ▸ he) he'.2
    · obtain ⟨i, hi, rfl⟩ := he
      obtain ⟨i', hi', rfl⟩ := he'
      obtain rfl : i = i' := gadgetBlock_disj hi hi' (enum_mem hj) (hx ▸ hx' ▸ enum_mem hj')
      rw [enum_inj hj hj' (hx.symm.trans hx')]
    · rw [← hx.2.1, ← hx'.2.1, ← hx.2.2, ← hx'.2.2]
    · rw [← hx.2, ← hx'.2, ← hx.1, ← hx'.1]
  · exact hAM.trans (Set.sUnion_subset fun E hE => Set.subset_sUnion_of_mem (hF' (hMF hE)))
  · -- `A` is a cover
    intro E hE
    obtain ⟨e, he, ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩⟩ := Set.mem_iUnion₂.mp hE
    · exact ⟨R e j, by simp, (hAR e j).mpr ⟨he, hj⟩⟩
    · rcases j with _ | j
      · exact ⟨base (enum e 0), by simp, (hAb _).mpr (hzero e he)⟩
      · exact ⟨R e j, by simp, (hAR e j).mpr ⟨he, hj⟩⟩
  · -- each member of `M` has exactly one vertex in `A`
    rintro E (⟨e, he, j, hj, rfl⟩ | ⟨e, he, j, hj, rfl⟩) <;> rw [Set.encard_eq_one]
    · refine ⟨R e j, Set.eq_singleton_iff_unique_mem.mpr
        ⟨⟨by simp, (hAR e j).mpr ⟨he.1, hj⟩⟩, ?_⟩⟩
      rintro (v | ⟨f, i⟩ | ⟨f, i⟩) ⟨hx, hxA⟩
      · simp at hx
      · exact absurd hxA (hAL _ _)
      · simp at hx; rw [hx.1, hx.2]
    · rcases j with _ | j
      · refine ⟨base (enum e 0), Set.eq_singleton_iff_unique_mem.mpr
          ⟨⟨by simp, (hAb _).mpr (hzero e (Or.inr he))⟩, ?_⟩⟩
        rintro (v | ⟨f, i⟩ | ⟨f, i⟩) ⟨hx, hxA⟩
        · simp at hx; rw [hx]
        · exact absurd hxA (hAL _ _)
        · simp at hx
      · refine ⟨R e j, Set.eq_singleton_iff_unique_mem.mpr
          ⟨⟨by simp, (hAR e j).mpr ⟨Or.inr he, hj⟩⟩, ?_⟩⟩
        rintro (v | ⟨f, i⟩ | ⟨f, i⟩) ⟨hx, hxA⟩
        · simp only [base_mem_outer] at hx
          exact absurd (hx ▸ (hAb _).mp hxA) (hsucc e he j hj)
        · exact absurd hxA (hAL _ _)
        · simp at hx; rw [hx.1, hx.2]

/-! ### `H₁` does not have the Kőnig property -/

section NotKonig

variable {M : Set (Set Vtx)} {A : Set Vtx}

/-- A member of `M` has at most one vertex in `A`. -/
theorem opt_unique (h : IsOptimalPair H1 M A) {E : Set Vtx} (hE : E ∈ M) {x y : Vtx}
    (hx : x ∈ E) (hxA : x ∈ A) (hy : y ∈ E) (hyA : y ∈ A) : x = y := by
  obtain ⟨z, hz⟩ := Set.encard_eq_one.mp (h.2.2.2 E hE)
  have h1 : x ∈ E ∩ A := ⟨hx, hxA⟩
  have h2 : y ∈ E ∩ A := ⟨hy, hyA⟩
  rw [hz] at h1 h2
  exact h1.trans h2.symm

/-- Two members of `M` with a common vertex are equal. -/
theorem opt_eq (h : IsOptimalPair H1 M A) {E E' : Set Vtx} (hE : E ∈ M) (hE' : E' ∈ M) {x : Vtx}
    (hx : x ∈ E) (hx' : x ∈ E') : E = E' := by
  by_contra hne
  exact Set.disjoint_left.mp (h.1.2 hE hE' hne) hx hx'

theorem inner_ne_outer {e f : Finset ℕ+} {i j : ℕ} : inner e i ≠ outer f j := by
  intro h
  have : base (enum f j) ∈ inner e i := by rw [h]; simp
  simp at this

theorem loc_L (h : IsOptimalPair H1 M A) {e : Finset ℕ+} {j : ℕ} (hA : L e j ∈ A) :
    inner e j ∈ M ∨ outer e j ∈ M := by
  obtain ⟨E, hE, hx⟩ := h.2.2.1 hA
  obtain ⟨f, -, ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩⟩ := mem_edges1.mp (h.1.1 hE) <;> simp at hx
  · rw [hx.1, hx.2]; exact Or.inl hE
  · rw [hx.2.1, hx.2.2]; exact Or.inr hE

theorem loc_R (h : IsOptimalPair H1 M A) {e : Finset ℕ+} {j : ℕ} (hA : R e j ∈ A) :
    inner e j ∈ M ∨ outer e (j + 1) ∈ M := by
  obtain ⟨E, hE, hx⟩ := h.2.2.1 hA
  obtain ⟨f, -, ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩⟩ := mem_edges1.mp (h.1.1 hE) <;> simp at hx
  · rw [hx.1, hx.2]; exact Or.inl hE
  · rw [hx.1, hx.2]; exact Or.inr hE

/-- Every inner edge has a vertex in `A`. -/
theorem cov_inner (h : IsOptimalPair H1 M A) {e : Finset ℕ+} (he : IsAK e) {j : ℕ}
    (hj : j + 1 < e.card) : L e j ∈ A ∨ R e j ∈ A := by
  obtain ⟨x, hx, hxA⟩ := h.2.1.2 _ (mem_edges1.mpr ⟨e, he, Or.inl ⟨j, hj, rfl⟩⟩)
  rcases x with v | ⟨f, i⟩ | ⟨f, i⟩ <;> simp at hx <;> obtain ⟨rfl, rfl⟩ := hx
  · exact Or.inl hxA
  · exact Or.inr hxA

/-- Propagation to the right. -/
theorem go_up (h : IsOptimalPair H1 M A) {e : Finset ℕ+} (he : IsAK e) {j : ℕ}
    (hM : outer e j ∈ M) (hL : L e j ∉ A) :
    ∀ d, j + d < e.card → outer e (j + d) ∈ M ∧ L e (j + d) ∉ A ∧
      (0 < d → base (enum e (j + d)) ∉ A) := by
  intro d
  induction d with
  | zero => exact fun _ => ⟨hM, hL, fun h => absurd h (lt_irrefl 0)⟩
  | succ d ih =>
    intro hd
    obtain ⟨h1, h2, -⟩ := ih (by omega)
    have hR : R e (j + d) ∈ A := (cov_inner h he (by omega)).resolve_left h2
    have h3 : outer e (j + d + 1) ∈ M := by
      refine (loc_R h hR).resolve_left fun hin => ?_
      exact inner_ne_outer (opt_eq h hin h1 (x := L e (j + d)) (by simp) (by simp; omega))
    refine ⟨h3, fun hA => ?_, fun _ hA => ?_⟩
    · have := opt_unique h h3 (x := L e (j + d + 1)) (y := R e (j + d))
        (by
          simp only [L_mem_outer, and_self, and_true]
          by_contra hlt
          -- a vertex `L` in `A` lies in some hyperedge, so its index is valid
          obtain ⟨E, hE, hx⟩ := h.2.2.1 hA
          obtain ⟨f, -, ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩⟩ := mem_edges1.mp (h.1.1 hE) <;>
            simp at hx
          · obtain ⟨rfl, rfl⟩ := hx; omega
          · obtain ⟨hx, rfl, rfl⟩ := hx; omega) hA (by simp) hR
      simp at this
    · have := opt_unique h h3 (x := base (enum e (j + d + 1))) (y := R e (j + d))
        (by simp) hA (by simp) hR
      simp at this

/-- Propagation to the left. -/
theorem go_down (h : IsOptimalPair H1 M A) {e : Finset ℕ+} (he : IsAK e) :
    ∀ j, j < e.card → outer e j ∈ M → (∀ i, i + 1 = j → R e i ∉ A) →
      ∀ i < j, outer e i ∈ M ∧ base (enum e i) ∉ A := by
  intro j
  induction j with
  | zero => intro _ _ _ i hi; omega
  | succ j ih =>
    intro hj hM hR i hi
    have hL : L e j ∈ A := (cov_inner h he hj).resolve_right (hR j rfl)
    have h3 : outer e j ∈ M := by
      refine (loc_L h hL).resolve_left fun hin => ?_
      exact inner_ne_outer (opt_eq h hin hM (x := R e j) (by simp) (by simp))
    have hLm : L e j ∈ outer e j := by simpa using hj
    have hb : base (enum e j) ∉ A := fun hA => by
      have := opt_unique h h3 (x := base (enum e j)) (by simp) hA hLm hL
      simp at this
    obtain rfl | hlt : i = j ∨ i < j := by omega
    · exact ⟨h3, hb⟩
    · refine ih (by omega) h3 (fun i' hi' hA => ?_) i hlt
      have := opt_unique h h3 (x := R e i') (by simpa using hi') hA hLm hL
      simp at this

/-- If an outer edge in `M` has its base vertex in `A`, then all the outer edges of the gadget are
in `M` and no other base vertex of the gadget is in `A`. -/
theorem selected_of_base (h : IsOptimalPair H1 M A) {e : Finset ℕ+} (he : IsAK e) {j : ℕ}
    (hj : j < e.card) (hM : outer e j ∈ M) (hb : base (enum e j) ∈ A) :
    ∀ i < e.card, outer e i ∈ M ∧ (i ≠ j → base (enum e i) ∉ A) := by
  have hL : L e j ∉ A := fun hA => by
    obtain hin | - := loc_L h hA
    · obtain ⟨f, -, ⟨i, hi, hfi⟩ | ⟨i, -, hfi⟩⟩ := mem_edges1.mp (h.1.1 hin)
      · have hm : L e j ∈ inner f i := hfi ▸ (by simp)
        obtain ⟨rfl, rfl⟩ := L_mem_inner.mp hm
        exact inner_ne_outer (opt_eq h hin hM (x := L e j) (by simp) (by simpa using hi))
      · exact inner_ne_outer hfi
    · obtain ⟨E, hE, hx⟩ := h.2.2.1 hA
      have hlt : j + 1 < e.card := by
        obtain ⟨f, -, ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩⟩ := mem_edges1.mp (h.1.1 hE) <;> simp at hx
        · obtain ⟨rfl, rfl⟩ := hx; exact hi
        · obtain ⟨hx, rfl, rfl⟩ := hx; exact hx
      have := opt_unique h hM (x := base (enum e j)) (y := L e j) (by simp) hb
        (by simpa using hlt) hA
      simp at this
  have hR : ∀ i, i + 1 = j → R e i ∉ A := fun i hi hA => by
    have := opt_unique h hM (x := base (enum e j)) (y := R e i) (by simp) hb (by simpa using hi) hA
    simp at this
  intro i hi
  obtain hlt | rfl | hlt := lt_trichotomy i j
  · obtain ⟨h1, h2⟩ := go_down h he j hj hM hR i hlt
    exact ⟨h1, fun _ => h2⟩
  · exact ⟨hM, fun h => absurd rfl h⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    obtain ⟨h1, -, h2⟩ := go_up h he hM hL (d + 1) (by omega)
    exact ⟨h1, fun _ => h2 (by omega)⟩

/-- If no base vertex of `e` is in `A`, then all the outer edges of its gadget are in `M`. -/
theorem selected_of_empty (h : IsOptimalPair H1 M A) {e : Finset ℕ+} (he : IsAK e)
    (hb : ∀ j < e.card, base (enum e j) ∉ A) : ∀ i < e.card, outer e i ∈ M := by
  have hcov : ∀ j < e.card, (j + 1 < e.card ∧ L e j ∈ A) ∨ ∃ i, i + 1 = j ∧ R e i ∈ A := by
    intro j hj
    obtain ⟨x, hx, hxA⟩ := h.2.1.2 _ (mem_edges1.mpr ⟨e, he, Or.inr ⟨j, hj, rfl⟩⟩)
    obtain rfl | ⟨hlt, rfl⟩ | ⟨i, hi, rfl⟩ := hx
    · exact absurd hxA (hb j hj)
    · exact Or.inl ⟨hlt, hxA⟩
    · exact Or.inr ⟨i, hi, hxA⟩
  -- some inner edge has both vertices in `A`
  obtain ⟨j, hj, hL, hR⟩ : ∃ j, j + 1 < e.card ∧ L e j ∈ A ∧ R e j ∈ A := by
    by_contra! hno
    have hall : ∀ j < e.card, j + 1 < e.card ∧ L e j ∈ A := by
      intro j
      induction j with
      | zero => exact fun hj => (hcov 0 hj).resolve_right (by rintro ⟨i, hi, -⟩; omega)
      | succ j ih =>
        intro hj
        obtain ⟨h1, h2⟩ := ih (by omega)
        refine (hcov _ hj).resolve_right ?_
        rintro ⟨i, hi, hRi⟩
        obtain rfl : i = j := by omega
        exact hno i h1 h2 hRi
    have hpos : 0 < e.card := Finset.card_pos.mpr he.choose
    have := (hall (e.card - 1) (by omega)).1
    omega
  have hin : inner e j ∉ M := fun hin => by
    have := opt_unique h hin (x := L e j) (y := R e j) (by simp) hL (by simp) hR
    simp at this
  have h1 : outer e j ∈ M := (loc_L h hL).resolve_left hin
  have h2 : outer e (j + 1) ∈ M := (loc_R h hR).resolve_left hin
  intro i hi
  obtain hlt | rfl | hlt := lt_trichotomy i j
  · refine (go_down h he j (by omega) h1 (fun i' hi' hA => ?_) i hlt).1
    have := opt_unique h h1 (x := R e i') (y := L e j) (by simpa using hi') hA
      (by simpa using hj) hL
    simp at this
  · exact h1
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have hL' : L e (j + 1) ∉ A := fun hA => by
      obtain ⟨E, hE, hx⟩ := h.2.2.1 hA
      have hlt : j + 1 + 1 < e.card := by
        obtain ⟨f, -, ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩⟩ := mem_edges1.mp (h.1.1 hE) <;> simp at hx
        · obtain ⟨rfl, rfl⟩ := hx; exact hi
        · obtain ⟨hx, rfl, rfl⟩ := hx; exact hx
      have := opt_unique h h2 (x := L e (j + 1)) (y := R e j) (by simpa using hlt) hA (by simp) hR
      simp at this
    have := (go_up h he h2 hL' d (by omega)).1
    rwa [show j + d + 1 = j + 1 + d by omega]

/-- Two gadgets with all their outer edges in `M` and a common base vertex are equal. -/
theorem selected_eq (h : IsOptimalPair H1 M A) {e f : Finset ℕ+} {v : ℕ+}
    (he : ∀ i < e.card, outer e i ∈ M) (hf : ∀ i < f.card, outer f i ∈ M)
    (hve : v ∈ e) (hvf : v ∈ f) (hcard : 1 < e.card) : e = f := by
  obtain ⟨i, hi, hiv⟩ := exists_enum hve
  obtain ⟨j, hj, hjv⟩ := exists_enum hvf
  have heq := opt_eq h (he i hi) (hf j hj) (x := base v) (by simp [hiv]) (by simp [hjv])
  by_cases hlt : i + 1 < e.card
  · have : L e i ∈ outer f j := heq ▸ (by simpa using hlt)
    simp at this; exact this.2.1
  · have : R e (i - 1) ∈ outer f j := heq ▸ (by simp; omega)
    simp at this; exact this.2

/-- Every infinite set of positive integers contains two distinct sets `e`, `f` with `|e| = min e`
and `|f| = min f` that have a common element. -/
theorem exists_two_AK {W : Set ℕ+} (hW : W.Infinite) : ∃ e f : Finset ℕ+, IsAK e ∧ IsAK f ∧
    (e : Set ℕ+) ⊆ W ∧ (f : Set ℕ+) ⊆ W ∧ e ≠ f ∧ 1 < e.card ∧ ∃ v, v ∈ e ∧ v ∈ f := by
  classical
  obtain ⟨w, hw, hw1⟩ := (hW.sdiff (Set.finite_singleton 1)).nonempty
  have hw2 : 2 ≤ (w : ℕ) := by
    have h1 : (w : ℕ) ≠ 1 := fun h => hw1 (PNat.eq h)
    have := w.pos; omega
  obtain ⟨t, ht, hcard⟩ := (hW.sdiff (Set.finite_Iic w)).exists_subset_card_eq (w : ℕ)
  have key : ∀ x ∈ t, IsAK (insert w (t.erase x)) ∧ (insert w (t.erase x)).card = w ∧
      ((insert w (t.erase x) : Finset ℕ+) : Set ℕ+) ⊆ W := by
    intro x hx
    have hwt : w ∉ t.erase x := fun h => (ht (Finset.mem_of_mem_erase h)).2 (Set.mem_Iic.mpr le_rfl)
    have hc : (insert w (t.erase x)).card = w := by
      rw [Finset.card_insert_of_notMem hwt, Finset.card_erase_of_mem hx, hcard]; omega
    refine ⟨⟨⟨w, Finset.mem_insert_self _ _⟩, ?_⟩, hc, ?_⟩
    · rw [hc]; congr 1
      refine le_antisymm (Finset.le_min' _ _ _ fun y hy => ?_)
        (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
      obtain rfl | hy := Finset.mem_insert.mp hy
      · exact le_rfl
      · exact (not_le.mp (ht (Finset.mem_of_mem_erase hy)).2).le
    · intro y hy
      obtain rfl | hy := Finset.mem_insert.mp (Finset.mem_coe.mp hy)
      · exact hw
      · exact (ht (Finset.mem_of_mem_erase hy)).1
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (show 1 < t.card by omega)
  refine ⟨_, _, (key x hx).1, (key y hy).1, (key x hx).2.2, (key y hy).2.2, fun heq => ?_,
    by rw [(key x hx).2.1]; omega, w, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
  have hmem : y ∈ insert w (t.erase x) :=
    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩)
  rw [heq] at hmem
  obtain rfl | hmem := Finset.mem_insert.mp hmem
  · exact (ht hy).2 (Set.mem_Iic.mpr le_rfl)
  · exact absurd rfl (Finset.mem_erase.mp hmem).1

theorem H1_not_konig : ¬ Konig H1 := by
  rintro ⟨M, A, h⟩
  let B : Set ℕ+ := {v | base v ∈ A}
  -- All but finitely many base vertices are in `A`.
  have hW : Bᶜ.Finite := by
    by_contra hinf
    obtain ⟨e, f, he, hf, heW, hfW, hne, hcard, v, hve, hvf⟩ := exists_two_AK hinf
    exact hne (selected_eq h
      (selected_of_empty h he fun j hj => heW (enum_mem hj))
      (selected_of_empty h hf fun j hj => hfW (enum_mem hj)) hve hvf hcard)
  have hB : B.Infinite := fun hfin => Set.infinite_univ (by simpa using hfin.union hW)
  -- Each of them lies in a set `e` with all outer edges in `M` and no other vertex in `A`.
  have hsel : ∀ a ∈ B, ∃ e, IsAK e ∧ a ∈ e ∧ (∀ i < e.card, outer e i ∈ M) ∧
      ∀ b ∈ e, b ∈ B → b = a := by
    intro a ha
    obtain ⟨E, hE, hx⟩ := h.2.2.1 ha
    obtain ⟨e, he, ⟨j, -, rfl⟩ | ⟨j, hj, rfl⟩⟩ := mem_edges1.mp (h.1.1 hE)
    · simp at hx
    · rw [base_mem_outer] at hx
      have hs := selected_of_base h he hj hE (hx ▸ ha)
      refine ⟨e, he, hx ▸ enum_mem hj, fun i hi => (hs i hi).1, fun b hb hbB => ?_⟩
      obtain ⟨i, hi, rfl⟩ := exists_enum hb
      by_contra hne
      exact (hs i hi).2 (fun hij => hne (by rw [hij, hx])) hbB
  choose! e heAK hae hsel hone using hsel
  -- The sizes are bounded, and the minimum determines the gadget.
  have hcard : ∀ a ∈ B, (e a).card ≤ Bᶜ.ncard + 1 := by
    intro a ha
    have hsub : (((e a).erase a : Finset ℕ+) : Set ℕ+) ⊆ Bᶜ := fun b hb hbB =>
      (Finset.mem_erase.mp hb).1 (hone a ha b (Finset.mem_of_mem_erase hb) hbB)
    have := Set.ncard_le_ncard hsub hW
    rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (hae a ha)] at this
    omega
  have hinj : Set.InjOn (fun a => (e a).card) B := by
    intro a ha b hb hab
    simp only at hab
    obtain ⟨hna, hma⟩ := heAK a ha
    obtain ⟨hnb, hmb⟩ := heAK b hb
    have hmin : (e a).min' hna = (e b).min' hnb := PNat.eq (by rw [← hma, ← hmb, hab])
    by_cases h1 : 1 < (e a).card
    · have heq : e a = e b := selected_eq h (hsel a ha) (hsel b hb)
        ((e a).min'_mem hna) (hmin ▸ (e b).min'_mem hnb) h1
      exact hone b hb a (heq ▸ hae a ha) ha
    · have hle : (e a).card ≤ 1 := by omega
      have hle' : (e b).card ≤ 1 := by omega
      rw [Finset.card_le_one.mp hle a (hae a ha) _ ((e a).min'_mem hna),
        Finset.card_le_one.mp hle' b (hae b hb) _ ((e b).min'_mem hnb), hmin]
  exact hB (Set.Finite.of_finite_image
    ((Set.finite_Iic (Bᶜ.ncard + 1)).subset (Set.image_subset_iff.mpr hcard)) hinj)

end NotKonig

theorem exists_bounded_counterexample : ∃ (α : Type) (H : Hypergraph α),
    (∀ E ∈ H.edgeSet, E.Finite ∧ E.ncard ≤ 3) ∧ Premise63 H ∧ ¬ Konig H :=
  ⟨Vtx, H1, fun _ hE => ⟨(H1_edge hE).1, (H1_edge hE).2.2⟩, H1_premise, H1_not_konig⟩

theorem not_conjecture63_of_bounded : ¬ Conjecture63 := fun h =>
  H1_not_konig (h Vtx H1 (fun _ hE => (H1_edge hE).1) H1_premise)

end GollinHeuer
