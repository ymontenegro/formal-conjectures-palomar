/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import BorelCircleSquaring.Basic

/-!
# From an integral flow to a bijection

This is §6. The cells come from a maximal `2h`-discrete marker set `C`: a point `y` goes to the
marker at distance `≤ h` if there is one, and otherwise to the lexicographically least marker at
distance `≤ 2h`. The order is translation invariant, so the boundary of a cell lies in the union of
at most `2 * 5ᵈ` boundaries of cubes, two for each nearby marker.
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
namespace MarksUnger

section Matching
variable {d : ℕ} {X : Type*} [MeasurableSpace X] [AddAction (Fin d → ℤ) X]

local instance {α : Type*} : MeasurableSpace (Finset α) := ⊤
local instance {α : Type*} : DiscreteMeasurableSpace (Finset α) := ⟨fun _ => trivial⟩

lemma measurable_finset {α : Type*} [Countable α] {f : X → Finset α}
    (h : ∀ a, MeasurableSet {x | a ∈ f x}) : Measurable f := by
  refine measurable_to_countable' fun S => ?_
  have : f ⁻¹' {S} = ⋂ a, {x | a ∈ f x ↔ a ∈ S} := by
    ext x; simp [Finset.ext_iff]
  rw [this]
  refine .iInter fun a => ?_
  by_cases ha : a ∈ S
  · simp only [ha, iff_true]; exact h a
  · simp only [ha, iff_false]; exact (h a).compl

lemma measurable_move (hact : MeasurableAction d X) {β : Type*} [MeasurableSpace β] {D : X → β}
    (hD : Measurable D) {h : X → Fin d → ℤ} (hh : Measurable h) :
    Measurable fun y => D (h y +ᵥ y) := by
  have : Measurable fun q : (Fin d → ℤ) × X => D (q.1 +ᵥ q.2) :=
    measurable_from_prod_countable_right fun g => hD.comp (hact g)
  exact this.comp (hh.prodMk measurable_id)

/-- **Matching.** `a y +ᵥ y` is the centre of the cell of `y`; `P r` and `Q r` are the parts of `A`
and `B` in the cell of `r`. The tokens `(g, l) ∈ U r` leave `r` and arrive at `g +ᵥ r`. -/
theorem exists_bijection_of_tokens (hact : MeasurableAction d X) {A B : Set X} {a : X → Fin d → ℤ}
    (ha : Measurable a)
    {P Q : X → Finset (Fin d → ℤ)} {U V : X → Finset ((Fin d → ℤ) × ℕ)}
    (mP : Measurable P) (mQ : Measurable Q) (mU : Measurable U) (mV : Measurable V)
    (hP : ∀ r v, v ∈ P r ↔ v +ᵥ r ∈ A ∧ a (v +ᵥ r) = -v)
    (hQ : ∀ r v, v ∈ Q r ↔ v +ᵥ r ∈ B ∧ a (v +ᵥ r) = -v)
    (cP : ∀ r, (P r).card = (U r).card) (cQ : ∀ r, (Q r).card = (V r).card)
    (hUV : ∀ r g l, (g, l) ∈ U r ↔ (-g, l) ∈ V (g +ᵥ r)) {L : ℕ}
    (bP : ∀ r, ∀ v ∈ P r, Near L v) (bQ : ∀ r, ∀ v ∈ Q r, Near L v)
    (bU : ∀ r, ∀ q ∈ U r, Near L q.1) :
    ∃ γ : X → Fin d → ℤ, Measurable γ ∧ (∀ x ∈ A, Near (3 * L) (γ x)) ∧
      BijOn (fun x => γ x +ᵥ x) A B := by
  classical
  have ex : ∀ (α β : Type) [Nonempty β] (S : Finset α) (W : Finset β), ∃ f : α → β,
      S.card = W.card → BijOn f S W := fun α β _ S W => by
    by_cases h : S.card = W.card
    · obtain ⟨f, hf⟩ := S.finite_toSet.exists_bijOn_of_encard_eq (t := (W : Set β))
        (by simp [Set.encard_coe_eq_coe_finsetCard, h])
      exact ⟨f, fun _ => hf⟩
    · exact ⟨fun _ => Classical.arbitrary β, fun h' => absurd h' h⟩
  choose α hα using fun (S : Finset (Fin d → ℤ)) (W : Finset ((Fin d → ℤ) × ℕ)) => ex _ _ S W
  choose β hβ using fun (W : Finset ((Fin d → ℤ) × ℕ)) (S : Finset (Fin d → ℤ)) => ex _ _ W S
  let r : X → X := fun y => a y +ᵥ y
  let σ : X → (Fin d → ℤ) × ℕ := fun y => α (P (r y)) (U (r y)) (-a y)
  let s : X → X := fun y => ((σ y).1 + a y) +ᵥ y
  let w : X → Fin d → ℤ := fun y => β (V (s y)) (Q (s y)) (-(σ y).1, (σ y).2)
  have hs : ∀ y, s y = (σ y).1 +ᵥ r y := fun y => by simp [s, r, add_vadd]
  have mσ : Measurable σ := by
    have h1 : Measurable fun q : (Finset (Fin d → ℤ) × Finset ((Fin d → ℤ) × ℕ)) × (Fin d → ℤ) =>
        α q.1.1 q.1.2 (-q.2) := Measurable.of_discrete
    exact h1.comp (((measurable_move hact mP ha).prodMk (measurable_move hact mU ha)).prodMk ha)
  have m1 : Measurable fun y => (σ y).1 + a y := by
    have h1 : Measurable fun q : ((Fin d → ℤ) × ℕ) × (Fin d → ℤ) => q.1.1 + q.2 :=
      Measurable.of_discrete
    exact h1.comp (mσ.prodMk ha)
  have mw : Measurable w := by
    have h1 : Measurable fun q : (Finset ((Fin d → ℤ) × ℕ) × Finset (Fin d → ℤ)) ×
        ((Fin d → ℤ) × ℕ) => β q.1.1 q.1.2 (-q.2.1, q.2.2) := Measurable.of_discrete
    exact h1.comp (((measurable_move hact mV m1).prodMk (measurable_move hact mQ m1)).prodMk mσ)
  have memP : ∀ y ∈ A, -a y ∈ P (r y) := fun y hy => by
    rw [hP]; simp [r, vadd_vadd, hy]
  have memσ : ∀ y ∈ A, σ y ∈ U (r y) := fun y hy => (hα _ _ (cP _)).mapsTo (memP y hy)
  have memV : ∀ y ∈ A, (-(σ y).1, (σ y).2) ∈ V (s y) := fun y hy => by
    rw [hs, ← hUV]; exact memσ y hy
  have memw : ∀ y ∈ A, w y ∈ Q (s y) := fun y hy => (hβ _ _ (cQ _).symm).mapsTo (memV y hy)
  have hz : ∀ y, (w y + ((σ y).1 + a y)) +ᵥ y = w y +ᵥ s y := fun y => by simp [s, add_vadd]
  refine ⟨fun y => w y + ((σ y).1 + a y), ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : Measurable fun q : (Fin d → ℤ) × (Fin d → ℤ) => q.1 + q.2 := Measurable.of_discrete
    exact h1.comp (mw.prodMk m1)
  · intro y hy j
    have h1 := abs_le.mp (bQ _ _ (memw y hy) j)
    have h2 := abs_le.mp (bU _ _ (memσ y hy) j)
    have h3 := abs_le.mp (bP _ _ (memP y hy) j)
    simp only [Pi.neg_apply, Pi.add_apply] at h1 h2 h3 ⊢
    rw [abs_le]; push_cast; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  · intro y hy
    change (w y + ((σ y).1 + a y)) +ᵥ y ∈ B
    rw [hz]; exact ((hQ _ _).mp (memw y hy)).1
  · intro y hy y' hy' h
    change (w y + ((σ y).1 + a y)) +ᵥ y = (w y' + ((σ y').1 + a y')) +ᵥ y' at h
    rw [hz, hz] at h
    have e1 := ((hQ _ _).mp (memw y hy)).2
    have e2 := ((hQ _ _).mp (memw y' hy')).2
    rw [h, e2] at e1
    have e3 : w y = w y' := (neg_injective e1).symm
    have e4 : s y = s y' := by rw [e3] at h; exact vadd_left_cancel _ h
    have e5 : (-(σ y).1, (σ y).2) = (-(σ y').1, (σ y').2) := by
      refine (hβ _ _ (cQ (s y)).symm).injOn (memV y hy) (e4 ▸ memV y' hy') ?_
      change w y = _
      rw [e3, e4]
    have e6 : σ y = σ y' := by
      simp only [Prod.mk.injEq, neg_inj] at e5; exact Prod.ext e5.1 e5.2
    have e7 : r y = r y' := by
      rw [hs, hs, e6] at e4; exact vadd_left_cancel _ e4
    have e8 : -a y = -a y' := by
      refine (hα _ _ (cP (r y))).injOn (memP y hy) (e7 ▸ memP y' hy') ?_
      change σ y = _
      rw [e6, e7]
    have e9 : a y +ᵥ y = a y' +ᵥ y' := e7
    rw [neg_injective e8] at e9; exact vadd_left_cancel _ e9
  · intro z hzB
    have h1 : -a z ∈ Q (r z) := by rw [hQ]; simp [r, vadd_vadd, hzB]
    obtain ⟨⟨g, l⟩, hg, hgw⟩ := (hβ _ _ (cQ (r z)).symm).surjOn h1
    have hU : (-g, l) ∈ U (g +ᵥ r z) := by rw [hUV]; simpa [vadd_vadd] using hg
    obtain ⟨v, hv, hvσ⟩ := (hα _ _ (cP (g +ᵥ r z))).surjOn hU
    obtain ⟨k1, k2⟩ := (hP _ _).mp hv
    refine ⟨v +ᵥ (g +ᵥ r z), k1, ?_⟩
    set y := v +ᵥ (g +ᵥ r z) with hy
    change (w y + ((σ y).1 + a y)) +ᵥ y = z
    have er : r y = g +ᵥ r z := by
      change a y +ᵥ y = _
      rw [k2, hy, vadd_vadd, neg_add_cancel, zero_vadd]
    have eσ : σ y = (-g, l) := by simp only [σ, er, k2, neg_neg]; exact hvσ
    have es : s y = r z := by rw [hs, eσ, er]; simp
    have ew : w y = -a z := by simp only [w, es, eσ, neg_neg]; exact hgw
    rw [hz, ew, es]; simp [r]

end Matching

/-! ## Assignment to cells -/

section Cells
variable {d : ℕ}

/-- The cube of centre 0 and radius `r`. -/
def box (d r : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(r:ℤ)) r

lemma mem_box {r : ℕ} {g : Fin d → ℤ} : g ∈ box d r ↔ Near r g := by
  simp [box, Near, abs_le]

lemma card_box (r : ℕ) : (box d r).card = (2 * r + 1) ^ d := by
  simp only [box, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1; omega

lemma Near.add {r s : ℕ} {g h : Fin d → ℤ} (hg : Near r g) (hh : Near s h) :
    Near (r + s) (g + h) := fun j => by
  have := abs_add_le (g j) (h j); have := hg j; have := hh j
  simp only [Pi.add_apply]; push_cast; linarith

lemma Near.mono {r s : ℕ} (h : r ≤ s) {g : Fin d → ℤ} (hg : Near r g) : Near s g := fun j =>
  (hg j).trans (by exact_mod_cast h)

lemma IsStep.near {p : Fin d → ℤ} (h : IsStep p) : Near 1 p := fun j => by simpa using h j

/-- The least element in the lexicographic order. -/
def lexmin (S : Finset (Fin d → ℤ)) : Fin d → ℤ :=
  if h : S.Nonempty then ofLex ((S.map toLex.toEmbedding).min' (h.map)) else 0

lemma lexmin_mem {S : Finset (Fin d → ℤ)} (h : S.Nonempty) : lexmin S ∈ S := by
  have := (S.map toLex.toEmbedding).min'_mem h.map
  rw [lexmin, dite_eq_left h]
  obtain ⟨x, hx, e⟩ := Finset.mem_map.mp this
  rw [← e]; exact hx

lemma lexmin_le {S : Finset (Fin d → ℤ)} {x : Fin d → ℤ} (hx : x ∈ S) :
    toLex (lexmin S) ≤ toLex x := by
  rw [lexmin, dite_eq_left ⟨x, hx⟩]
  exact Finset.min'_le _ _ (Finset.mem_map_of_mem _ hx)

lemma lexmin_translate {S S' : Finset (Fin d → ℤ)} (h : S.Nonempty) (p : Fin d → ℤ)
    (hS : ∀ g, g ∈ S ↔ g - p ∈ S') : lexmin S' = lexmin S - p := by
  have h1 := lexmin_mem h
  have h' : S'.Nonempty := ⟨_, (hS _).mp h1⟩
  have h2 := lexmin_mem h'
  have k1 : toLex (lexmin S') ≤ toLex (lexmin S - p) := lexmin_le ((hS _).mp h1)
  have k2 : toLex (lexmin S) ≤ toLex (lexmin S' + p) := lexmin_le ((hS _).mpr (by simpa using h2))
  refine toLex.injective (le_antisymm k1 ?_)
  have := add_le_add_left k2 (toLex (-p))
  simpa [← toLex_add, ← sub_eq_add_neg] using this

variable {X : Type*} [MeasurableSpace X] [AddAction (Fin d → ℤ) X]

theorem exists_assignment (hact : MeasurableAction d X) (hl : IsFree d X) {h : ℕ} {C : Set X}
    (hC : MeasurableSet C) (hd : Discrete d (2 * h) C)
    (hmax : ∀ x, ∃ g : Fin d → ℤ, Near (2 * h) g ∧ g +ᵥ x ∈ C) :
    ∃ a : X → Fin d → ℤ, Measurable a ∧ (∀ y, Near (2 * h) (a y)) ∧ (∀ y, a y +ᵥ y ∈ C) ∧
      (∀ y g, Near h g → g +ᵥ y ∈ C → a y = g) ∧
      ∀ y p, a (p +ᵥ y) ≠ a y - p → ∃ ρ, (ρ = h ∨ ρ = 2 * h) ∧ ∃ g : Fin d → ℤ, g +ᵥ y ∈ C ∧
        ¬ (Near ρ g ↔ Near ρ (g - p)) := by
  classical
  let : MeasurableSpace (Finset (Fin d → ℤ)) := ⊤
  have : DiscreteMeasurableSpace (Finset (Fin d → ℤ)) := ⟨fun _ => trivial⟩
  let K : ℕ → X → Finset (Fin d → ℤ) := fun r y => (box d r).filter fun g => g +ᵥ y ∈ C
  have mK : ∀ r y g, g ∈ K r y ↔ Near r g ∧ g +ᵥ y ∈ C := fun r y g => by simp [K, mem_box]
  have hK : ∀ r, Measurable (K r) := fun r => measurable_finset fun g => by
    simp only [mK]
    by_cases hg : Near r g
    · simp only [hg, true_and]; exact hact g hC
    · simp only [hg, false_and, ofPred_false]; exact .empty
  have ne : ∀ y, (K (2 * h) y).Nonempty := fun y => by
    obtain ⟨g, h1, h2⟩ := hmax y; exact ⟨g, (mK _ _ _).mpr ⟨h1, h2⟩⟩
  let a : X → Fin d → ℤ := fun y =>
    if (K h y).Nonempty then lexmin (K h y) else lexmin (K (2 * h) y)
  have ha : ∀ y, a y ∈ K (2 * h) y := fun y => by
    by_cases hy : (K h y).Nonempty
    · simp only [a, ite_eq_left hy]
      have := (mK _ _ _).mp (lexmin_mem hy)
      exact (mK _ _ _).mpr ⟨this.1.mono (by omega), this.2⟩
    · simp only [a, ite_eq_right hy]; exact lexmin_mem (ne y)
  refine ⟨a, ?_, fun y => ((mK _ _ _).mp (ha y)).1, fun y => ((mK _ _ _).mp (ha y)).2, ?_, ?_⟩
  · have h1 : Measurable fun q : Finset (Fin d → ℤ) × Finset (Fin d → ℤ) =>
        if q.1.Nonempty then lexmin q.1 else lexmin q.2 := Measurable.of_discrete
    exact h1.comp ((hK h).prodMk (hK (2 * h)))
  · intro y g hg hgy
    have hn : (K h y).Nonempty := ⟨g, (mK _ _ _).mpr ⟨hg, hgy⟩⟩
    have h1 := (mK _ _ _).mp (lexmin_mem hn)
    simp only [a, ite_eq_left hn]
    set m := lexmin (K h y)
    have h2 : (m - g) +ᵥ (g +ᵥ y) = m +ᵥ y := by simp [vadd_vadd]
    have h3 : Near (2 * h) (m - g) := by
      rw [sub_eq_add_neg, two_mul]; exact h1.1.add (near_neg hg)
    exact sub_eq_zero.mp (hl _ _ (hd _ hgy _ h3 (by rw [h2]; exact h1.2)))
  · intro y p hne
    by_contra hcon
    push Not at hcon
    have key : ∀ ρ, (ρ = h ∨ ρ = 2 * h) → ∀ g, g ∈ K ρ y ↔ g - p ∈ K ρ (p +ᵥ y) := by
      intro ρ hρ g
      rw [mK, mK]
      have e : (g - p) +ᵥ (p +ᵥ y) = g +ᵥ y := by simp [vadd_vadd]
      rw [e]
      by_cases hg : g +ᵥ y ∈ C
      · simp only [hg, and_true]; exact hcon ρ hρ g hg
      · simp [hg]
    have k1 := key h (Or.inl rfl)
    have k2 := key (2 * h) (Or.inr rfl)
    apply hne
    by_cases hy : (K h y).Nonempty
    · have hy' : (K h (p +ᵥ y)).Nonempty := by
        obtain ⟨g, hg⟩ := hy; exact ⟨_, (k1 g).mp hg⟩
      simp only [a, ite_eq_left hy, ite_eq_left hy']
      exact lexmin_translate hy p k1
    · have hy' : ¬ (K h (p +ᵥ y)).Nonempty := by
        rintro ⟨g, hg⟩; exact hy ⟨g + p, (k1 _).mpr (by simpa using hg)⟩
      simp only [a, ite_eq_right hy, ite_eq_right hy']
      exact lexmin_translate (ne y) p k2

/-- There are at most `5ᵈ` markers near a point. -/
lemma card_markers_le (hl : IsFree d X) {h : ℕ} {C : Set X} (hd : Discrete d (2 * h) C) (r : X)
    (M : Finset (Fin d → ℤ)) (hM : ∀ t ∈ M, Near (4 * h + 1) t ∧ t +ᵥ r ∈ C) :
    M.card ≤ 5 ^ d := by
  classical
  have hinj : Set.InjOn (fun q : (Fin d → ℤ) × (Fin d → ℤ) => q.1 + q.2)
      (M ×ˢ box d h : Finset _) := by
    rintro ⟨t, e⟩ h1 ⟨t', e'⟩ h2 h3
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, mem_box] at h1 h2 h3
    have k : t' - t = e - e' := by rw [sub_eq_sub_iff_add_eq_add, ← h3]; abel
    have k1 : Near (2 * h) (t' - t) := by
      rw [k, sub_eq_add_neg, two_mul]; exact h1.2.add (near_neg h2.2)
    have k2 : (t' - t) +ᵥ (t +ᵥ r) = t' +ᵥ r := by simp [vadd_vadd]
    have k3 := hl _ _ (hd _ (hM t h1.1).2 _ k1 (by rw [k2]; exact (hM t' h2.1).2))
    have k4 : t = t' := (sub_eq_zero.mp k3).symm
    subst k4
    simpa using h3
  have h1 : (M ×ˢ box d h).card ≤ (box d (5 * h + 1)).card := by
    refine Finset.card_le_card_of_injOn _ ?_ hinj
    rintro ⟨t, e⟩ hq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, mem_box] at hq ⊢
    exact ((hM t hq.1).1.add hq.2).mono (by omega)
  rw [Finset.card_product, card_box, card_box] at h1
  have h2 : (2 * (5 * h + 1) + 1) ^ d ≤ 5 ^ d * (2 * h + 1) ^ d := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) d
  exact Nat.le_of_mul_le_mul_right (h1.trans h2) (by positivity)

/-- The shell between the radii `ρ-1` and `ρ+1`. -/
def shell (d ρ : ℕ) : Finset (Fin d → ℤ) := box d (ρ + 1) \ box d (ρ - 1)

lemma card_shell {ρ : ℕ} (h : 1 ≤ ρ) :
    ((shell d ρ).card : ℝ) = (2 * ρ + 3) ^ d - (2 * ρ - 1) ^ d := by
  have hs : box d (ρ - 1) ⊆ box d (ρ + 1) := fun g hg => by
    rw [mem_box] at hg ⊢; exact hg.mono (by omega)
  rw [shell, Finset.cast_card_sdiff hs, card_box, card_box]
  push_cast [Nat.cast_sub h]; ring_nf

lemma mem_shell {ρ : ℕ} (h : 1 ≤ ρ) {g p : Fin d → ℤ} (hp : IsStep p)
    (hn : ¬ (Near ρ g ↔ Near ρ (g - p))) : g ∈ shell d ρ := by
  rw [shell, Finset.mem_sdiff, mem_box, mem_box]
  have hp1 := hp.near
  constructor
  · by_cases h1 : Near ρ g
    · exact h1.mono (by omega)
    · have h2 : Near ρ (g - p) := by tauto
      simpa using h2.add hp1
  · intro h1
    apply hn
    have h2 := h1.add (near_neg hp1)
    rw [← sub_eq_add_neg, Nat.sub_add_cancel h] at h2
    exact ⟨fun _ => h2, fun _ => h1.mono (by omega)⟩

/-- For large `h` the boundary of the cubes is negligible compared with their volume. -/
lemma eventually_shell_le (K δ : ℝ) (hδ : 0 < δ) : ∀ᶠ h : ℕ in atTop,
    K * (((2 * h + 3) ^ d - (2 * h - 1) ^ d) + ((4 * h + 3) ^ d - (4 * h - 1) ^ d)) ≤
      δ * (2 * h + 1 : ℝ) ^ d := by
  have hx : Tendsto (fun h : ℕ => (1:ℝ) / (2 * h + 1)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have hf : Continuous fun x : ℝ => K * (((1 + 2 * x) ^ d - (1 - 2 * x) ^ d) +
      ((2 + x) ^ d - (2 - 3 * x) ^ d)) := by fun_prop
  have h1 := (hf.tendsto 0).comp hx
  simp only [mul_zero, add_zero, sub_zero, sub_self] at h1
  filter_upwards [h1.eventually (gt_mem_nhds hδ)] with h hh
  have hp : (0:ℝ) < 2 * h + 1 := by positivity
  have hq : (0:ℝ) < (2 * h + 1) ^ d := by positivity
  have e : ∀ x y : ℝ, x * (2 * h + 1) = y → y ^ d = x ^ d * (2 * h + 1) ^ d := fun x y e => by
    rw [← e, mul_pow]
  have e1 := e (1 + 2 * (1 / (2 * h + 1))) (2 * h + 3) (by field_simp; ring)
  have e2 := e (1 - 2 * (1 / (2 * h + 1))) (2 * h - 1) (by field_simp; ring)
  have e3 := e (2 + 1 / (2 * h + 1)) (4 * h + 3) (by field_simp; ring)
  have e4 := e (2 - 3 * (1 / (2 * h + 1))) (4 * h - 1) (by field_simp; ring)
  rw [e1, e2, e3, e4]
  have := mul_le_mul_of_nonneg_right hh.le hq.le
  simp only [Function.comp] at this
  linarith

/-- **§6.** A bounded integral Borel flow with divergence `1_A - 1_B`, together with a positive
density of `A` in large cubes, yields a Borel bijection `A → B` of bounded displacement. -/
theorem exists_bijection_of_flow {d : ℕ} {X : Type*} [MeasurableSpace X] [AddAction (Fin d → ℤ) X]
    (hact : MeasurableAction d X) (hl : IsFree d X) (hm : HasMarkers d X) {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) {ψ : (Fin d → ℤ) → X → ℤ} {c : ℕ}
    (hψ : ∀ g, Measurable (ψ g)) (ha : Antisymm ψ) (hc : ∀ g x, |ψ g x| ≤ c)
    (hdiv : ∀ x, A.indicator 1 x - B.indicator 1 x = divergence ψ x) {δ : ℝ} (hδ : 0 < δ) {N₀ : ℕ}
    (hcont : ∀ N, N₀ ≤ N → ∀ x : X,
      δ * (N : ℝ) ^ d ≤ {v ∈ (cube d N : Set (Fin d → ℤ)) | v +ᵥ x ∈ A}.ncard) :
    ∃ (L : ℕ) (γ : X → Fin d → ℤ), Measurable γ ∧ (∀ x ∈ A, Near L (γ x)) ∧
      BijOn (fun x => γ x +ᵥ x) A B := by
  classical
  obtain ⟨h, hgr, hh1, hhN⟩ := ((eventually_shell_le (d := d) (c * 5 ^ d * (steps d).card) δ hδ).and
    ((eventually_ge_atTop 1).and (eventually_ge_atTop N₀))).exists
  obtain ⟨C, hC, hCd, hCm⟩ := hm (2 * h)
  obtain ⟨a, a1, a2, a3, a4, a5⟩ := exists_assignment hact hl hC hCd hCm
  let _ : MeasurableSpace (Finset (Fin d → ℤ)) := ⊤
  have : DiscreteMeasurableSpace (Finset (Fin d → ℤ)) := ⟨fun _ => trivial⟩
  let cell : X → Finset (Fin d → ℤ) := fun r => (box d (2 * h)).filter fun v => a (v +ᵥ r) = -v
  have mem_cell : ∀ r v, v ∈ cell r ↔ a (v +ᵥ r) = -v := fun r v => by
    simp only [cell, Finset.mem_filter, mem_box, and_iff_right_iff_imp]
    intro e
    have := near_neg (a2 (v +ᵥ r)); rwa [e, neg_neg] at this
  have cell_meas : ∀ v, MeasurableSet {r | a (v +ᵥ r) = -v} := fun v =>
    (a1.comp (hact v)) (measurableSet_singleton _)
  let P : X → Finset (Fin d → ℤ) := fun r => (cell r).filter fun v => v +ᵥ r ∈ A
  let Q : X → Finset (Fin d → ℤ) := fun r => (cell r).filter fun v => v +ᵥ r ∈ B
  have hP : ∀ r v, v ∈ P r ↔ v +ᵥ r ∈ A ∧ a (v +ᵥ r) = -v := fun r v => by
    simp only [P, Finset.mem_filter, mem_cell, and_comm]
  have hQ : ∀ r v, v ∈ Q r ↔ v +ᵥ r ∈ B ∧ a (v +ᵥ r) = -v := fun r v => by
    simp only [Q, Finset.mem_filter, mem_cell, and_comm]
  have mP : Measurable P := measurable_finset fun v => by
    simp only [hP]; exact (hact v hA).inter (cell_meas v)
  have mQ : Measurable Q := measurable_finset fun v => by
    simp only [hQ]; exact (hact v hB).inter (cell_meas v)
  -- the arrival cell of the edge `(v, p)`, seen from `r`
  let G : X → (Fin d → ℤ) × (Fin d → ℤ) → Fin d → ℤ := fun r q =>
    a (q.2 +ᵥ (q.1 +ᵥ r)) + q.2 + q.1
  let W : ℕ := 4 * h + 1
  let Ψ : (Fin d → ℤ) → X → ℤ := fun g r =>
    ∑ q ∈ (cell r ×ˢ steps d) with G r q = g, ψ q.2 (q.1 +ᵥ r)
  have hG : ∀ r, ∀ q ∈ cell r ×ˢ steps d, G r q ∈ box d W := fun r q hq => by
    rw [Finset.mem_product, mem_steps] at hq
    rw [mem_box]
    have h1 : Near (2 * h) q.1 := mem_box.mp (Finset.mem_filter.mp hq.1).1
    exact (((a2 _).add hq.2.near).add h1).mono (by omega)
  have mΨ : ∀ g, Measurable (Ψ g) := fun g => by
    have e : Ψ g = fun r => ∑ q ∈ box d (2 * h) ×ˢ steps d,
        if a (q.1 +ᵥ r) = -q.1 ∧ G r q = g then ψ q.2 (q.1 +ᵥ r) else 0 := by
      funext r
      simp only [Ψ]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext q
      simp only [cell, Finset.mem_filter, Finset.mem_product]; tauto
    rw [e]
    refine Finset.measurable_sum _ fun q _ => Measurable.ite ?_ ((hψ _).comp (hact _))
      measurable_const
    have h1 : Measurable fun r => a (q.2 +ᵥ (q.1 +ᵥ r)) := a1.comp ((hact _).comp (hact _))
    have h2 : {r | G r q = g} = (fun r => a (q.2 +ᵥ (q.1 +ᵥ r))) ⁻¹' {g - q.1 - q.2} := by
      ext r; simp only [G, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
      constructor
      · intro e; rw [← e]; abel
      · intro e; rw [e]; abel
    have h3 := (cell_meas q.1).inter (h2 ▸ h1 (measurableSet_singleton _) : MeasurableSet
        {r | G r q = g})
    exact h3
  have aΨ : ∀ g r, Ψ g r = -Ψ (-g) (g +ᵥ r) := fun g r => by
    simp only [Ψ]
    rw [← Finset.sum_neg_distrib]
    have mem : ∀ g r (q : (Fin d → ℤ) × (Fin d → ℤ)),
        q ∈ (cell r ×ˢ steps d).filter (fun q => G r q = g) ↔
          (a (q.1 +ᵥ r) = -q.1 ∧ IsStep q.2) ∧ a (q.2 +ᵥ (q.1 +ᵥ r)) + q.2 + q.1 = g :=
      fun g r q => by rw [Finset.mem_filter, Finset.mem_product, mem_cell, mem_steps]
    have pn : ∀ {p : Fin d → ℤ}, IsStep p → IsStep (-p) := fun hp i => by simpa using hp i
    have t1 : ∀ (g v p : Fin d → ℤ) (r : X), (p + v - g) +ᵥ (g +ᵥ r) = p +ᵥ (v +ᵥ r) := by
      intro g v p r; rw [vadd_vadd, vadd_vadd]; congr 1; abel
    have t2 : ∀ (g v p : Fin d → ℤ) (r : X),
        (-p) +ᵥ ((p + v - g) +ᵥ (g +ᵥ r)) = v +ᵥ r := by
      intro g v p r; rw [t1, neg_vadd_vadd]
    refine Finset.sum_nbij' (fun q => (q.2 + q.1 - g, -q.2)) (fun q => (q.2 + q.1 + g, -q.2))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨v, p⟩ hq
      rw [mem] at hq ⊢
      obtain ⟨⟨q1, q2⟩, q3⟩ := hq
      simp only at q1 q2 q3 ⊢
      rw [t2, t1, q1]
      exact ⟨⟨by rw [← q3]; abel, pn q2⟩, by abel⟩
    · rintro ⟨v, p⟩ hq
      rw [mem] at hq ⊢
      obtain ⟨⟨q1, q2⟩, q3⟩ := hq
      simp only at q1 q2 q3 ⊢
      have t3 : (p + v + g) +ᵥ r = p +ᵥ (v +ᵥ (g +ᵥ r)) := by
        rw [vadd_vadd, vadd_vadd]
      rw [t3, neg_vadd_vadd, q1]
      exact ⟨⟨by rw [eq_comm, neg_eq_iff_eq_neg, ← sub_eq_zero, ← sub_eq_zero.mpr q3]; abel,
        pn q2⟩, by abel⟩
    · rintro ⟨v, p⟩ _; exact Prod.ext (by simp only; abel) (neg_neg p)
    · rintro ⟨v, p⟩ _; exact Prod.ext (by simp only; abel) (neg_neg p)
    · rintro ⟨v, p⟩ _
      simp only
      rw [t1]; exact ha p _
  have Ψ0 : ∀ r, Ψ 0 r = 0 := fun r => by
    have := aΨ 0 r; simp only [neg_zero, zero_vadd] at this; omega
  have dΨ : ∀ r, ∑ g ∈ box d W, Ψ g r = (P r).card - (Q r).card := fun r => by
    simp only [Ψ]
    rw [Finset.sum_fiberwise_of_maps_to (hG r), Finset.sum_product]
    change ∑ v ∈ cell r, ∑ p ∈ steps d, ψ p (v +ᵥ r) = _
    have : ∀ v : Fin d → ℤ, ∑ p ∈ steps d, ψ p (v +ᵥ r) =
        A.indicator 1 (v +ᵥ r) - B.indicator 1 (v +ᵥ r) := fun v => (hdiv _).symm
    simp only [this, Finset.sum_sub_distrib, P, Q, Set.indicator_apply, Pi.one_apply,
      Finset.sum_boole]
  -- the outflow of a cell is at most the number of points of `A` in it
  have bound : ∀ r, ∑ g ∈ box d W, (Ψ g r).toNat ≤ (P r).card := fun r => by
    by_cases hr : r ∈ C
    swap
    · have hv : cell r = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        rw [mem_cell] at hv
        have := a3 (v +ᵥ r); rw [hv, neg_vadd_vadd] at this; exact hr this
      have : ∀ g, Ψ g r = 0 := fun g => by simp [Ψ, hv]
      simp [this]
    let Fr := (cell r ×ˢ steps d).filter fun q => G r q ≠ 0
    have s1 : ∑ g ∈ box d W, |Ψ g r| ≤ c * Fr.card := by
      have e : ((c * Fr.card : ℕ) : ℤ) = ∑ g ∈ box d W,
          ∑ q ∈ (cell r ×ˢ steps d) with G r q = g, if G r q ≠ 0 then (c:ℤ) else 0 := by
        rw [Finset.sum_fiberwise_of_maps_to (hG r), ← Finset.sum_filter, Finset.sum_const]
        simp [Fr, mul_comm]
      push_cast at e
      rw [e]
      refine Finset.sum_le_sum fun g _ => ?_
      by_cases hg : g = 0
      · subst hg; rw [Ψ0, abs_zero]
        exact Finset.sum_nonneg fun q _ => by split_ifs <;> simp
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
        rw [ite_eq_left (by rw [(Finset.mem_filter.mp hq).2]; exact hg)]
        exact hc _ _
    let M := (box d W).filter fun t => t +ᵥ r ∈ C
    have hM : M.card ≤ 5 ^ d := card_markers_le hl hCd r M fun t ht => by
      have := Finset.mem_filter.mp ht; exact ⟨mem_box.mp this.1, this.2⟩
    have s2 : Fr.card ≤ 5 ^ d * ((shell d h).card + (shell d (2 * h)).card) *
        (steps d).card := by
      have hsub : Fr ⊆ ((M ×ˢ (shell d h ∪ shell d (2 * h))) ×ˢ steps d).image
          fun q => (q.1.1 - q.1.2, q.2) := by
        rintro ⟨v, p⟩ hq
        simp only [Fr, Finset.mem_filter, Finset.mem_product, G] at hq
        obtain ⟨⟨hv, hp⟩, hne⟩ := hq
        have hv' := (mem_cell _ _).mp hv
        have hv2 : Near (2 * h) v := mem_box.mp (Finset.mem_filter.mp hv).1
        obtain ⟨ρ, hρ, g, hg, hgn⟩ := a5 (v +ᵥ r) p (fun e => hne (by rw [e, hv']; abel))
        have hgc := mem_shell (by omega) (mem_steps.mp hp) hgn
        have hg2 : Near (ρ + 1) g := by
          rw [shell, Finset.mem_sdiff, mem_box] at hgc; exact hgc.1
        refine Finset.mem_image.mpr ⟨((g + v, g), p), ?_, by simp⟩
        simp only [Finset.mem_product, Finset.mem_union, M, Finset.mem_filter, mem_box]
        refine ⟨⟨⟨(hg2.add hv2).mono (by omega), by rw [add_vadd]; exact hg⟩, ?_⟩, hp⟩
        rcases hρ with rfl | rfl
        · exact Or.inl hgc
        · exact Or.inr hgc
      refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
      rw [Finset.card_product, Finset.card_product]
      gcongr
      exact Finset.card_union_le _ _
    have s3 : δ * ((2 * h + 1 : ℕ) : ℝ) ^ d ≤ (P r).card := by
      let o : Fin d → ℤ := fun _ => h
      refine (hcont (2 * h + 1) (by omega) ((-o) +ᵥ r)).trans ?_
      have e : {v ∈ (cube d (2 * h + 1) : Set (Fin d → ℤ)) | v +ᵥ ((-o) +ᵥ r) ∈ A} =
          ((cube d (2 * h + 1)).filter fun v => v +ᵥ ((-o) +ᵥ r) ∈ A : Finset _) := by
        ext v; simp
      rw [e, Set.ncard_coe_finset]
      norm_cast
      refine Finset.card_le_card_of_injOn (fun v => v - o) ?_ (fun v _ v' _ e =>
          sub_left_injective e)
      intro v hv
      simp only [Finset.coe_filter, mem_ofPred_eq, cube, Fintype.mem_piFinset, Finset.mem_Ico] at hv
      have hvo : (v - o) +ᵥ r = v +ᵥ ((-o) +ᵥ r) := by rw [vadd_vadd, sub_eq_add_neg]
      rw [Finset.mem_coe, hP]
      refine ⟨by rw [hvo]; exact hv.2, a4 _ _ (near_neg fun i => ?_)
          (by rw [neg_vadd_vadd]; exact hr)⟩
      have := hv.1 i
      simp only [Pi.sub_apply, o]; rw [abs_le]; push_cast at this; constructor <;> linarith
    have s4 : ((c * Fr.card : ℕ) : ℝ) ≤ (P r).card := by
      refine le_trans ?_ s3
      have k1 := card_shell (d := d) hh1
      have k2 := card_shell (d := d) (ρ := 2 * h) (by omega)
      have k3 : (Fr.card : ℝ) ≤ 5 ^ d * ((shell d h).card + (shell d (2 * h)).card) *
        (steps d).card := by exact_mod_cast s2
      push_cast at k2 ⊢
      rw [k1, k2] at k3
      exact (mul_le_mul_of_nonneg_left k3 (Nat.cast_nonneg c)).trans
        (le_of_eq_of_le (by ring) hgr)
    have s5 : (c * Fr.card : ℕ) ≤ (P r).card := by exact_mod_cast s4
    zify
    refine (Finset.sum_le_sum fun g _ => ?_).trans (s1.trans (by exact_mod_cast s5))
    rw [Int.toNat_eq_max]; exact max_le (le_abs_self _) (abs_nonneg _)
  -- tokens
  let n₀ : X → ℕ := fun r => (P r).card - ∑ g ∈ box d W, (Ψ g r).toNat
  let n : (Fin d → ℤ) → X → ℕ := fun g r => if g = 0 then n₀ r else (Ψ g r).toNat
  let m : (Fin d → ℤ) → X → ℕ := fun g r => if g = 0 then n₀ r else (Ψ (-g) (g +ᵥ r)).toNat
  let F : ((Fin d → ℤ) → X → ℕ) → X → Finset ((Fin d → ℤ) × ℕ) := fun n r =>
    ((box d W).sigma fun g => Finset.range (n g r)).map (Equiv.sigmaEquivProd _ _).toEmbedding
  have memF : ∀ n r g l, (g, l) ∈ F n r ↔ Near W g ∧ l < n g r := fun n r g l => by
    simp only [F, Finset.mem_map_equiv, Finset.mem_sigma, Finset.mem_range, mem_box]; rfl
  have cardF : ∀ n r, (F n r).card = ∑ g ∈ box d W, n g r := fun n r => by
    simp [F, Finset.card_sigma]
  have hnat : Measurable fun z : ℤ => z.toNat := Measurable.of_discrete
  have mn₀ : Measurable n₀ := by
    have h1 : Measurable fun S : Finset (Fin d → ℤ) => S.card := Measurable.of_discrete
    have h2 : Measurable fun q : ℕ × ℕ => q.1 - q.2 := Measurable.of_discrete
    exact h2.comp ((h1.comp mP).prodMk
      (Finset.measurable_sum _ fun g _ => hnat.comp (mΨ g)))
  have mn : ∀ g, Measurable (n g) := fun g => by
    by_cases hg : g = 0
    · simp only [n, ite_eq_left hg]; exact mn₀
    · simp only [n, ite_eq_right hg]; exact hnat.comp (mΨ g)
  have mm : ∀ g, Measurable (m g) := fun g => by
    by_cases hg : g = 0
    · simp only [m, ite_eq_left hg]; exact mn₀
    · simp only [m, ite_eq_right hg]; exact hnat.comp ((mΨ _).comp (hact g))
  have mF : ∀ n, (∀ g, Measurable (n g)) →
      @Measurable _ _ _ ⊤ (F n) := fun n hn => measurable_finset fun q => by
    obtain ⟨g, l⟩ := q
    simp only [memF]
    by_cases hg : Near W g
    · simp only [hg, true_and]; exact hn g measurableSet_Ioi
    · simp only [hg, false_and, ofPred_false]; exact .empty
  have h0W : (0 : Fin d → ℤ) ∈ box d W := by rw [mem_box]; intro i; simp
  have cP : ∀ r, (P r).card = (F n r).card := fun r => by
    rw [cardF, ← Finset.add_sum_erase _ _ h0W]
    have e1 : ∑ g ∈ (box d W).erase 0, n g r = ∑ g ∈ (box d W).erase 0, (Ψ g r).toNat :=
      Finset.sum_congr rfl fun g hg => by simp only [n, ite_eq_right (Finset.ne_of_mem_erase hg)]
    have e2 := Finset.add_sum_erase _ (fun g => (Ψ g r).toNat) h0W
    simp only [Ψ0, Int.toNat_zero, zero_add] at e2
    have e3 : n 0 r = (P r).card - ∑ g ∈ box d W, (Ψ g r).toNat := by simp [n, n₀]
    have := bound r
    rw [e1, e2, e3]; omega
  have cQ : ∀ r, (Q r).card = (F m r).card := fun r => by
    rw [cardF, ← Finset.add_sum_erase _ _ h0W]
    have e1 : ∑ g ∈ (box d W).erase 0, m g r = ∑ g ∈ (box d W).erase 0, (-Ψ g r).toNat :=
      Finset.sum_congr rfl fun g hg => by
        simp only [m, ite_eq_right (Finset.ne_of_mem_erase hg)]; rw [aΨ g r, neg_neg]
    have e2 := Finset.add_sum_erase _ (fun g => (-Ψ g r).toNat) h0W
    simp only [Ψ0, neg_zero, Int.toNat_zero, zero_add] at e2
    have e3 : m 0 r = (P r).card - ∑ g ∈ box d W, (Ψ g r).toNat := by simp [m, n₀]
    have h1 := bound r
    have h2 := dΨ r
    have h3 : ∑ g ∈ box d W, Ψ g r = ((∑ g ∈ box d W, (Ψ g r).toNat : ℕ) : ℤ) -
        ((∑ g ∈ box d W, (-Ψ g r).toNat : ℕ) : ℤ) := by
      push_cast; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun g _ => by omega
    rw [e1, e2, e3]; omega
  have hUV : ∀ r g l, (g, l) ∈ F n r ↔ (-g, l) ∈ F m (g +ᵥ r) := fun r g l => by
    rw [memF, memF]
    have h1 : Near W (-g) ↔ Near W g := ⟨fun h => by simpa using near_neg h, near_neg⟩
    rw [h1]
    by_cases hg : g = 0
    · subst hg; simp [n, m]
    · simp only [n, m, ite_eq_right hg, neg_eq_zero, neg_neg, neg_vadd_vadd]
  obtain ⟨γ, g1, g2, g3⟩ := exists_bijection_of_tokens hact a1 mP mQ (mF n mn) (mF m mm) hP hQ cP cQ
      hUV (L := W)
    (fun r v hv => (mem_box.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1).mono
      (by omega))
    (fun r v hv => (mem_box.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1).mono
      (by omega))
    (fun r q hq => ((memF n r q.1 q.2).mp hq).1)
  exact ⟨3 * W, γ, g1, g2, g3⟩

end Cells

end MarksUnger
