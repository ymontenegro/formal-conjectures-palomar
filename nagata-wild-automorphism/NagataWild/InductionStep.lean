/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import NagataWild.InductionBasic
public import NagataWild.SUProperties

/-!
# The simultaneous induction

Propositions 6.2 and 6.3 of Kuroda, arXiv:0801.0117v2, in rank 3. The results of §§3–5 enter through
the structure `Inputs`, which is constructed in `NagataWild.Induction`.
-/

@[expose] public noncomputable section

open MvPolynomial Nagata
namespace NagataWild
namespace Induct
variable {k : Type*} [Field k]

/-- Hypothesis (6.1) of 6.3. -/
structure H61 (F : Fin 3 → P k) (s : ℕ) (δ : ℝ) : Prop where
  odd : Odd s
  s3 : 3 ≤ s
  d0 : gr (F 0) = s * δ
  d1 : gr (F 1) = 2 * δ
  lo : (s - 2) * δ + gr2 (F 0) (F 1) ≤ gr (F 2)
  hi : gr (F 2) < s * δ
  ni : ∀ l : ℕ, gr (F 2) ≠ l * gr (F 1)

variable (k) in
/-- The results of §§3–5 used by the induction. -/
structure Inputs : Prop where
  l33 : ∀ {f g φ : P k}, Indep2 f g → φ ∈ gen f g → ¬ Formal f g φ → gr f < gr g → gr φ ≤ gr g →
    (∀ l : ℕ, gr g ≠ l * gr f) →
    ∃ s : ℕ, Odd s ∧ 3 ≤ s ∧ 2 * gr g = s * gr f ∧
      (s - 2) * (gr f / 2) + gr2 f g ≤ gr φ ∧ (gr φ ≤ gr f → s = 3)
  p6 : ∀ {F G : Fin 3 → P k}, QuasiSU F G → grT G < grT F
  p44 : ∀ {F G : Fin 3 → P k} {i : Fin 3} {q : P k}, QuasiSU F G → q ∈ others F i →
    gr (F i + q) ≤ gr (F i) → (i = 2 → ¬ Trivial F G) → QuasiSU (move F i q) G
  p52 : ∀ {F G : Fin 3 → P k} {σ : Equiv.Perm (Fin 3)}, QuasiSU (F ∘ σ) G →
    gr (F 1) < gr (F 0) → gr (F 2) < gr (F 0) → gr2 (F 0) (F 1) < gr (F 0) →
    σ = 1 ∧ Trivial F G
  p53 : ∀ {F : Fin 3 → P k} {s : ℕ} {δ : ℝ} {q : P k}, Indep3 F → H61 F s δ → q ∈ others F 1 →
    gr (F 1 + q) < gr (F 1) → gr (F 0) = 2 * gr (F 2)
  p54 : ∀ {F : Fin 3 → P k} {s : ℕ} {δ : ℝ} {q : P k}, Indep3 F → H61 F s δ → q ∈ others F 0 →
    gr (F 0 + q) < gr (F 0) → (∀ φ ∈ others F 0, φ ≠ 0 → gr φ ≠ gr (F 0 + q)) →
    (gr (F 0) = 2 * gr (F 2) ∨
      (2 * gr (F 1) = 3 * gr (F 2) ∧ ¬ AdmitsQSU (move F 0 q))) ∧
    ¬ AdmitsElem (move F 0 q) ∧
    (gr (F 0) = 2 * gr (F 2) → ∀ (σ : Equiv.Perm (Fin 3)) (G : Fin 3 → P k),
      QuasiSU (move F 0 q ∘ σ) G → σ = 1 ∧ QuasiSU F G)

/-! ### When there is cancellation -/

lemma not_formal_of_gr {f g φ : P k} (h0 : φ ≠ 0) (h : ∀ a b : ℕ, gr φ ≠ a * gr f + b * gr g) :
    ¬ Formal f g φ := fun hF => by
  obtain ⟨a, b, hab⟩ := hF.exists_eq h0; exact h a b hab

lemma not_formal_of_not_mem {f g φ : P k} (h : φ ∉ Algebra.adjoin k {f}) (hlt : gr φ < gr g) :
    ¬ Formal f g φ := fun hF => h (hF.mem_adjoin hlt)

lemma formal_symm {f g φ : P k} (h : Formal f g φ) : Formal g f φ := by
  classical
  obtain ⟨Φ, rfl, hu⟩ := h
  let e : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  refine ⟨rename e Φ, ?_, fun v hv => ?_⟩
  · rw [aeval_rename]; congr 1; congr 1; funext i; fin_cases i <;> simp [e]
  · rw [support_rename_of_injective e.injective] at hv
    obtain ⟨u, h, rfl⟩ := Finset.mem_image.mp hv
    have h0 : u.mapDomain e 0 = u 1 := by simp [e]
    have h1 : u.mapDomain e 1 = u 0 := by simp [e]
    rw [h0, h1]; linarith [hu u h]

/-! ### Lemmas at level `μ` -/

/-- 6.2 below `μ`. -/
def Below (k : Type*) [Field k] (μ : ℝ) : Prop := ∀ G : Fin 3 → P k, ClassA G → grT G < μ → Stable G

variable {F G : Fin 3 → P k} {i j l : Fin 3} {q : P k}

lemma grT_move_lt (h : gr (F i + q) < gr (F i)) : grT (move F i q) < grT F := by
  rw [grT_move]; linarith

lemma claim_1 (hB : Below k (grT F)) (h : InI F i) (hq : q ∈ others F i) : ClassA (move F i q) := by
  obtain ⟨p, hp, hlt, hA⟩ := h
  have := hB _ hA (grT_move_lt hlt) i (q - p) (by rw [others_move]; exact sub_mem hq hp)
  rwa [move_move, add_sub_cancel] at this

lemma others_le_move {p : P k} (hij : i ≠ j) (hp : p ∈ others (move F i p) j) :
    others F j ≤ others (move F i p) j := by
  unfold others at hp ⊢
  rw [Algebra.adjoin_le_iff]
  rintro _ ⟨m, hm, rfl⟩
  by_cases h : m = i
  · subst h
    have h1 : move F m p m ∈ Algebra.adjoin k (move F m p '' {j' | j' ≠ j}) :=
      Algebra.subset_adjoin ⟨m, hm, rfl⟩
    have := sub_mem h1 hp
    rwa [move_same, add_sub_cancel_right] at this
  · exact Algebra.subset_adjoin ⟨m, hm, move_ne F h p⟩

lemma adjoin_le_move {p : P k} (hli : l ≠ i) (hlj : l ≠ j) :
    Algebra.adjoin k {F l} ≤ others (move F i p) j := by
  rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
  exact Algebra.subset_adjoin ⟨l, hlj, move_ne F hli p⟩

/-- Replaces Claims 1(ii) and 1(iii). -/
lemma commuting_square {qi qj : P k} (hB : Below k (grT F)) (h : InI F i)
    (hij : i ≠ j) (hli : l ≠ i) (hlj : l ≠ j)
    (hqi : qi ∈ others F i) (hlt : gr (F i + qi) < gr (F i))
    (hqj : qj ∈ others F j) (hle : gr (F j + qj) ≤ gr (F j))
    (hs : qi ∈ Algebra.adjoin k {F l} ∨ qj ∈ Algebra.adjoin k {F l}) : ClassA (move F j qj) := by
  have hm : qj ∈ others (move F i qi) j ∧ qi ∈ others (move F j qj) i := by
    rcases hs with hs | hs
    · exact ⟨others_le_move hij (adjoin_le_move hli hlj hs) hqj, adjoin_le_move hlj hli hs⟩
    · exact ⟨adjoin_le_move hli hlj hs, others_le_move hij.symm (adjoin_le_move hlj hli hs) hqi⟩
  have h1 : ClassA (move F i qi) := claim_1 hB h hqi
  have hd1 := grT_move_lt hlt
  have h2 := hB _ h1 hd1 j qj hm.1
  have hd2 : grT (move (move F i qi) j qj) < grT F := by
    rw [grT_move, move_ne F hij.symm]; linarith
  have h3 := hB _ h2 hd2 i (-qi) (by
    rw [move_comm F hij, others_move]; exact neg_mem hm.2)
  rwa [move_comm F hij, move_move, add_neg_cancel, move_zero] at h3

/-- If `gr (F j)` is a multiple of `gr (F i)`, a power of `F i` lowers the degree of `F j`. -/
lemma exists_pow_drop (hF : Indep3 F) {r : ℕ} (hr : gr (F j) = r * gr (F i)) :
    ∃ p ∈ Algebra.adjoin k {F i}, gr (F j + p) < gr (F j) := by
  obtain ⟨c, _, h⟩ := gr_cancel (g := F i ^ r) (hF.gr_pos j) (by rw [gr_pow, hr])
  exact ⟨_, mul_mem (C_mem _ c) (pow_mem (Algebra.subset_adjoin rfl) r), h⟩

lemma adjoin_le_others (h : l ≠ i) : Algebra.adjoin k {F l} ≤ others F i := by
  rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]; exact mem_others h

/-- Claim 1(iv). -/
lemma claim_1_iv (hF : Indep3 F) (hB : Below k (grT F)) (hl : InI F l) (hli : l ≠ i) (hji : j ≠ i)
    {r : ℕ} (hr : gr (F j) = r * gr (F i)) : InI F j := by
  by_cases hlj : l = j
  · exact hlj ▸ hl
  obtain ⟨p, hp, hlt⟩ := exists_pow_drop hF hr
  obtain ⟨ql, hql, hltl, _⟩ := id hl
  exact ⟨p, adjoin_le_others hji.symm hp, hlt,
    commuting_square hB hl hlj hli.symm hji.symm hql hltl (adjoin_le_others hji.symm hp) hlt.le
        (.inr hp)⟩

/-- Claims 3(i), 3(ii) and 4, for the index `0`. -/
lemma claim_3 (hF : Indep3 F) (hB : Below k (grT F)) (hl : InI F i) (hi : i ≠ 0) (hj : j ≠ 0)
    (hij : j ≠ i) (h0 : ¬ InI F 0) (hq : q ∈ others F 0) (hle : gr (F 0 + q) ≤ gr (F 0))
    (hn : ¬ ClassA (move F 0 q)) :
    q ∉ Algebra.adjoin k {F j} ∧ (∀ r : ℕ, gr (F i) ≠ r * gr (F j)) ∧
      ∀ r : ℕ, gr (F 0) ≠ r * gr (F j) := by
  refine ⟨fun h => ?_, fun r hr => ?_, fun r hr => h0 (claim_1_iv hF hB hl hij.symm hj.symm hr)⟩
  · obtain ⟨p, hp, hlt, _⟩ := id hl
    exact hn (commuting_square hB hl hi hij hj hp hlt hq hle (.inr h))
  · obtain ⟨p, hp, hlt⟩ := exists_pow_drop hF hr
    exact hn (commuting_square hB hl hi hij hj (adjoin_le_others hij hp) hlt hq hle (.inl hp))

/-- Claim 3(iii) in rank 3. -/
lemma claim_3_iii (hF : Indep3 F) (hB : Below k (grT F)) (h2 : InI F 2) (h : gr (F 2) = gr (F 0)) :
    InI F 0 := by
  obtain ⟨c, hc, hlt⟩ := gr_cancel (hF.gr_pos 2) h.symm
  have hp : C c * F 0 ∈ others F 2 := mul_mem (C_mem _ c) (mem_others (by decide))
  have h1 := claim_1 hB h2 hp
  have hm : C (-c⁻¹) * (F 2 + C c * F 0) ∈ others (move F 2 (C c * F 0)) 0 := by
    refine mul_mem (C_mem _ _) ?_
    have := mem_others (F := move F 2 (C c * F 0)) (i := 0) (j := 2) (by decide)
    rwa [move_same] at this
  have h3 := ((hB _ h1 (grT_move_lt hlt) 0 _ hm).perm (Equiv.swap 0 2)).scale
    (c := ![c⁻¹, 1, -c]) (by intro i; fin_cases i <;> simp [hc])
  have hcc : (C c⁻¹ * C c : P k) = 1 := by rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  refine ⟨C c⁻¹ * F 2, mul_mem (C_mem _ _) (mem_others (by decide)), ?_, ?_⟩
  · have : F 0 + C c⁻¹ * F 2 = C c⁻¹ * (F 2 + C c * F 0) := by linear_combination -F 0 * hcc
    rw [this, gr_C_mul (inv_ne_zero hc), ← h]; exact hlt
  · convert h3 using 1
    funext i
    fin_cases i
    · simp [move, scale]; linear_combination -F 0 * hcc
    · simp [move, scale, show (Equiv.swap (0 : Fin 3) 2) 1 = 1 by decide]
    · simp [move, scale]; linear_combination (-F 2 - C c * F 0) * hcc

/-! ### Quasi Shestakov–Umirbaev reductions -/

/-- A trivial quasi reduction gives an elementary reduction that stays in `𝒜`. -/
lemma lemma_T (I : Inputs k) (hB : Below k (grT F)) (h : QuasiSU F G) (hA : ClassA G)
    (ht : Trivial F G) : InI F 2 := by
  obtain ⟨h0, c, hc⟩ := ht
  have hF1 : F 1 ∈ others G 0 := by
    have : F 1 = G 1 - C c := by rw [hc]; ring
    rw [this]; exact sub_mem (mem_others (by decide)) (C_mem _ c)
  have hle : Algebra.adjoin k {F 1} ≤ others G 0 := by
    rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]; exact hF1
  have hd := I.p6 h
  have h1 := hB G hA hd 0 (-(G 0 - F 0)) (neg_mem (hle h0))
  have e0 : G 0 + -(G 0 - F 0) = F 0 := by ring
  have hd1 : grT (move G 0 (-(G 0 - F 0))) < grT F := by
    rw [grT_move, e0]; linarith [h.su2a]
  have h2 := hB _ h1 hd1 1 (-C c) (neg_mem (C_mem _ c))
  refine ⟨G 2 - F 2, ?_, by simpa using h.su5, ?_⟩
  · have hg : gen (G 0) (G 1) ≤ others F 2 := by
      have m0 : F 0 ∈ others F 2 := mem_others (by decide)
      have m1 : F 1 ∈ others F 2 := mem_others (by decide)
      unfold gen
      rw [Algebra.adjoin_le_iff]
      rintro x (rfl | rfl)
      · have := add_mem m0 (adjoin_le_others (F := F) (i := 2) (l := 1) (by decide) h0)
        rwa [add_sub_cancel] at this
      · rw [hc]; exact add_mem m1 (C_mem _ c)
    exact hg h.su1c
  · convert h2 using 1
    funext i
    fin_cases i <;> simp [move, hc]

/-- Claim 2. -/
lemma claim_2 (I : Inputs k) (h : QuasiSU F G) (hA : ClassA G) (hq : q ∈ others F i)
    (hle : gr (F i + q) ≤ gr (F i)) (ht : i = 2 → ¬ Trivial F G) : ClassA (move F i q) :=
  .su 1 G (by simpa using I.p44 h hq hle ht) hA

/-! ### Reductions of minimal degree -/

lemma exists_min (hF : Indep3 F) (i : Fin 3) :
    ∃ q ∈ others F i, (∀ p ∈ others F i, gr (F i + q) ≤ gr (F i + p)) ∧
      ∀ φ ∈ others F i, φ ≠ 0 → gr φ ≠ gr (F i + q) := by
  obtain ⟨u, ⟨q, hq, rfl⟩, hmin⟩ := wf_weight.has_min
    {u | ∃ q ∈ others F i, ex (F i + q) = u} ⟨_, 0, zero_mem _, rfl⟩
  have hm : ∀ p ∈ others F i, gr (F i + q) ≤ gr (F i + p) := fun p hp =>
    not_lt.mp (hmin _ ⟨p, hp, rfl⟩)
  refine ⟨q, hq, hm, fun φ hφ _ he => ?_⟩
  have hpos : 0 < gr (F i + q) := by simpa using (indep3_move hF hq).gr_pos i
  obtain ⟨c, _, hlt⟩ := gr_cancel hpos he
  rw [add_assoc] at hlt
  exact absurd hlt (not_lt.mpr (hm _ (add_mem hq (mul_mem (C_mem _ c) hφ))))

/-- If two of the degrees are commensurable, the triple does not have the minimal degree. -/
lemma weightSum_lt (hF : Indep3 F) {a b : ℕ} (hb : 0 < b)
    (h : (a : ℝ) * gr (F 1) = b * gr (F 2)) : weightSum < grT F := by
  refine lt_of_le_of_ne hF.weightSum_le fun he => ?_
  have h1 : exT F = Finsupp.equivFunOnFinite.symm (fun _ => 1) := by
    apply weight_injective
    rw [weight_exT, ← he]; simp [weight, weightSum]
  have h2 : a • ex (F 1) = b • ex (F 2) := by
    apply weight_injective; rw [weight_smul, weight_smul]; exact h
  have h3 : ex (F 2) ≠ 0 := by
    intro h0; have := hF.gr_pos 2; simp [gr, h0] at this
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp h3
  have e1 := DFunLike.congr_fun h1 i
  have e2 := DFunLike.congr_fun h2 i
  simp only [exT, add_apply, smul_apply, smul_eq_mul,
    Finsupp.equivFunOnFinite_symm_apply_apply, FunLike.coe_zero, Pi.zero_apply] at e1 e2 hi
  have : ex (F 1) i ≠ 0 := by
    intro h0; rw [h0, mul_zero] at e2
    exact (Nat.mul_pos hb (Nat.pos_of_ne_zero hi)).ne e2
  omega

/-! ### Proposition 6.3 at level `μ` -/

lemma step_6_3 (I : Inputs k) (hA : ClassA F) (hB : Below k (grT F)) {s : ℕ} {δ : ℝ}
    (h : H61 F s δ) : InI F 2 := by
  have hF := hA.indep3
  have hs : (3 : ℝ) ≤ s := by exact_mod_cast h.s3
  have hδ : 0 < δ := by have := hF.gr_pos 1; rw [h.d1] at this; linarith
  have hsδ : 3 * δ ≤ s * δ := by nlinarith
  have hg2 : gr2 (F 0) (F 1) < 2 * δ := by have := h.lo; have := h.hi; nlinarith
  have hW : weightSum < grT F := by
    have h1 := weightSum_le_gr3 hF
    have h2 := gr3_le (F 0) (F 1) (F 2)
    have := h.d0; have := h.d1
    unfold grT; linarith
  -- final case: a quasi reduction
  have closing : ∀ (σ : Equiv.Perm (Fin 3)) (G : Fin 3 → P k), QuasiSU (F ∘ σ) G → ClassA G →
      InI F 2 := by
    intro σ G hQ hG
    obtain ⟨rfl, ht⟩ := I.p52 hQ (by rw [h.d0, h.d1]; linarith) (by rw [h.d0]; exact h.hi)
      (by rw [h.d0]; linarith)
    exact lemma_T I hB (by simpa using hQ) hG ht
  -- the case `0 ∈ I_F`
  have of_zero : InI F 0 → InI F 2 := by
    intro h0
    obtain ⟨p, hp, hltp, _⟩ := id h0
    obtain ⟨q, hq, hmin, hN⟩ := exists_min hF 0
    have hlt : gr (F 0 + q) < gr (F 0) := (hmin p hp).trans_lt hltp
    have hA' := claim_1 hB h0 hq
    obtain ⟨halt, hel, htr⟩ := I.p54 hF h hq hlt hN
    have hW' : weightSum < grT (move F 0 q) := by
      rcases halt with ha | ⟨ha, _⟩
      · refine weightSum_lt hA'.indep3 (a := s) (b := 4) (by norm_num) ?_
        rw [move_ne F (by decide), move_ne F (by decide), h.d1]
        have := h.d0; push_cast; linarith
      · refine weightSum_lt hA'.indep3 (a := 2) (b := 3) (by norm_num) ?_
        rw [move_ne F (by decide), move_ne F (by decide)]
        exact_mod_cast ha
    rcases hA'.inv hW' with ⟨i, r, hr, hltr, _⟩ | ⟨σ, G, hQ, hG⟩
    · exact absurd ⟨i, move (move F 0 q) i r, r, hr, rfl, by simpa using hltr⟩ hel
    · rcases halt with ha | ⟨_, ha⟩
      · exact closing 1 G (by simpa using (htr ha σ G hQ).2) hG
      · exact absurd ⟨σ, G, hQ⟩ ha
  rcases hA.inv hW with ⟨i, hi⟩ | ⟨σ, G, hQ, hG⟩
  · fin_cases i
    · exact of_zero hi
    · obtain ⟨p, hp, hlt, _⟩ := id hi
      have h2 := I.p53 hF h hp hlt
      exact of_zero (claim_1_iv hF hB hi (i := 2) (by decide) (by decide) (r := 2)
          (by exact_mod_cast h2))
    · exact hi
  · exact closing σ G hQ hG

/-! ### Proposition 6.2 at level `μ` -/

/-- Case (II): a quasi reduction is constructed. -/
lemma case_II (I : Inputs k) (hA : ClassA F) (hB : Below k (grT F))
    (h63 : ∀ F' : Fin 3 → P k, ClassA F' → grT F' ≤ grT F → ∀ s δ, H61 F' s δ → InI F' 2)
    (h2 : InI F 2) (h10 : gr (F 1) < gr (F 0)) (h20 : gr (F 2) < gr (F 0))
    (hn0 : ∀ l : ℕ, gr (F 0) ≠ l * gr (F 1)) (hn2 : ∀ l : ℕ, gr (F 2) ≠ l * gr (F 1)) :
    ∃ G, QuasiSU F G ∧ ClassA G := by
  have hF := hA.indep3
  obtain ⟨p, hp, hltp, _⟩ := id h2
  obtain ⟨q, hq, hmin, hN⟩ := exists_min hF 2
  have hlt : gr (F 2 + q) < gr (F 2) := (hmin p hp).trans_lt hltp
  have hgq := gr_eq_of_drop hlt
  have hG := claim_1 hB h2 hq
  have hno : ∀ a b : ℕ, gr (F 2) ≠ a * gr (F 0) + b * gr (F 1) := by
    intro a b he
    have p1 := hF.gr_pos 1; have p0 := hF.gr_pos 0
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact hn2 b (by simpa using he)
    · have : (1 : ℝ) ≤ a := by exact_mod_cast ha
      have : 0 ≤ (b : ℝ) * gr (F 1) := by positivity
      nlinarith
  have hq0 : q ≠ 0 := ne_zero_of_gr_pos (hgq ▸ hF.gr_pos 2)
  have hgen : q ∈ gen (F 1) (F 0) := by rwa [gen_symm, ← others_2]
  have hcan : ¬ Formal (F 1) (F 0) q := by
    refine not_formal_of_gr hq0 fun a b => ?_
    rw [hgq, add_comm]; exact hno b a
  obtain ⟨s, hs, hs3, he, _, _⟩ := I.l33 hF.i01.symm hgen hcan h10 (by rw [hgq]; exact h20.le) hn0
  have h62 : gr (F 2 + q) < gr (F 0) - gr (F 1) + gr2 (F 0) (F 1) := by
    by_contra hge
    push Not at hge
    have hH : H61 (move F 2 q) s (gr (F 1) / 2) := by
      refine ⟨hs, hs3, ?_, ?_, ?_, ?_, ?_⟩
      · rw [move_ne F (by decide)]; linarith
      · rw [move_ne F (by decide)]; ring
      · rw [move_ne F (by decide), move_ne F (by decide), move_same]; linarith
      · rw [move_same]; linarith
      · intro l hl
        rw [move_same, move_ne F (by decide)] at hl
        exact hN (F 1 ^ l) (pow_mem (mem_others (by decide)) l) (pow_ne_zero _ (hF.ne_zero 1))
          (by rw [gr_pow, hl])
    obtain ⟨r, hr, hltr, _⟩ := h63 _ hG (grT_move_lt hlt).le _ _ hH
    have hgr := gr_eq_of_drop hltr
    rw [others_move] at hr
    rw [move_same] at hgr
    refine hN r hr (ne_zero_of_gr_pos ?_) hgr
    rw [hgr]; simpa using hG.indep3.gr_pos 2
  refine ⟨move F 2 q, ?_, hG⟩
  have e0 : move F 2 q 0 = F 0 := move_ne F (by decide) q
  have e1 : move F 2 q 1 = F 1 := move_ne F (by decide) q
  have e2 : move F 2 q 2 = F 2 + q := move_same F 2 q
  refine ⟨hF, hG.indep3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [e0, e1, e2, sub_self, add_sub_cancel_left]
  · exact zero_mem _
  · exact zero_mem _
  · rwa [← others_2]
  · exact le_rfl
  · exact le_rfl
  · exact h10
  · exact hn0
  · exact h20.le
  · exact hno
  · exact hlt
  · exact h62

/-- Case (III): 6.3 at the same level. -/
lemma case_III (I : Inputs k) (hA : ClassA F)
    (h63 : ∀ F' : Fin 3 → P k, ClassA F' → grT F' ≤ grT F → ∀ s δ, H61 F' s δ → InI F' 2)
    (hq : q ∈ others F 2) (hle : gr (F 2 + q) ≤ gr (F 2)) (hqn : q ∉ Algebra.adjoin k {F 1})
    (h10 : gr (F 1) < gr (F 0)) (h20 : gr (F 2) < gr (F 0))
    (hn0 : ∀ l : ℕ, gr (F 0) ≠ l * gr (F 1)) (hn2 : ∀ l : ℕ, gr (F 2) ≠ l * gr (F 1)) :
    InI F 2 := by
  have hF := hA.indep3
  have hgq : gr q ≤ gr (F 2) := by
    have := gr_sub_le (F 2 + q) (F 2)
    rw [add_sub_cancel_left] at this
    exact this.trans (max_le hle le_rfl)
  have hgen : q ∈ gen (F 1) (F 0) := by rwa [gen_symm, ← others_2]
  have hcan : ¬ Formal (F 1) (F 0) q := not_formal_of_not_mem hqn (hgq.trans_lt h20)
  obtain ⟨s, hs, hs3, he, hlo, _⟩ := I.l33 hF.i01.symm hgen hcan h10 (hgq.trans h20.le) hn0
  rw [gr2_symm] at hlo
  exact h63 F hA le_rfl s (gr (F 1) / 2)
    ⟨hs, hs3, by linarith, by ring, hlo.trans hgq, by linarith, hn2⟩

/-- 6.2 for the index `0` when `2 ∈ I_F`. -/
lemma step_index_zero (I : Inputs k) (hA : ClassA F) (hB : Below k (grT F))
    (h63 : ∀ F' : Fin 3 → P k, ClassA F' → grT F' ≤ grT F → ∀ s δ, H61 F' s δ → InI F' 2)
    (h2 : InI F 2) (hq : q ∈ others F 0) (hle : gr (F 0 + q) ≤ gr (F 0)) :
    ClassA (move F 0 q) := by
  by_contra hn
  have hF := hA.indep3
  have h0 : ¬ InI F 0 := fun h => hn (claim_1 hB h hq)
  obtain ⟨a1, a2, a3⟩ := claim_3 (i := 2) (j := 1) hF hB h2 (by decide) (by decide) (by decide)
    h0 hq hle hn
  have a4 : gr (F 2) ≠ gr (F 0) := fun h => h0 (claim_3_iii hF hB h2 h)
  have d21 : gr (F 2) ≠ gr (F 1) := by simpa using a2 1
  have d01 : gr (F 0) ≠ gr (F 1) := by simpa using a3 1
  -- cases (II) and (III) transported by a permutation
  have tII : ∀ σ : Equiv.Perm (Fin 3), σ 2 = 2 → gr (F (σ 1)) < gr (F (σ 0)) →
      gr (F 2) < gr (F (σ 0)) → (∀ l : ℕ, gr (F (σ 0)) ≠ l * gr (F (σ 1))) →
      (∀ l : ℕ, gr (F 2) ≠ l * gr (F (σ 1))) → False := by
    intro σ hσ h10 h20 hn0 hn2
    have hBσ : Below k (grT (F ∘ σ)) := by rwa [grT_perm]
    obtain ⟨G, hQ, hG⟩ := case_II I (hA.perm σ) hBσ (by rwa [grT_perm])
      ((inI_perm σ F 2).mpr (by rwa [hσ])) h10 (by simpa [hσ] using h20) hn0
      (by simpa [hσ] using hn2)
    have := claim_2 I hQ hG (i := σ.symm 0) (q := q) (by simpa [others_perm] using hq)
      (by simpa using hle) (fun h => by
        rw [Equiv.symm_apply_eq, hσ] at h; exact absurd h (by decide))
    rw [move_perm, σ.apply_symm_apply, ClassA.perm_iff] at this
    exact hn this
  have tIII : ∀ σ : Equiv.Perm (Fin 3), σ 2 = 0 → q ∉ Algebra.adjoin k {F (σ 1)} →
      gr (F (σ 1)) < gr (F (σ 0)) → gr (F 0) < gr (F (σ 0)) →
      (∀ l : ℕ, gr (F (σ 0)) ≠ l * gr (F (σ 1))) →
      (∀ l : ℕ, gr (F 0) ≠ l * gr (F (σ 1))) → False := by
    intro σ hσ hqn h10 h20 hn0 hn2
    have := case_III I (F := F ∘ σ) (hA.perm σ) (by rwa [grT_perm]) (q := q)
      (by rwa [others_perm, hσ]) (by simpa [hσ] using hle) hqn h10
      (by simpa [hσ] using h20) hn0 (by simpa [hσ] using hn2)
    rw [inI_perm, hσ] at this
    exact h0 this
  rcases lt_or_gt_of_ne d01 with h01 | h01
  · rcases lt_or_gt_of_ne d21 with h21 | h21
    · -- the maximum is `F₁`
      by_cases hr : ∃ r : ℕ, gr (F 1) = r * gr (F 0)
      · obtain ⟨r, hr⟩ := hr
        have h1 : InI F 1 := claim_1_iv hF hB h2 (i := 0) (by decide) (by decide) hr
        obtain ⟨b1, b2, b3⟩ := claim_3 (i := 1) (j := 2) hF hB h1 (by decide) (by decide)
          (by decide) h0 hq hle hn
        exact tIII (Equiv.swap 0 1 * Equiv.swap 1 2) (by decide)
          (by simpa [show (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 1 = 2 by decide]
            using b1)
          (by simpa [show (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 1 = 2 by decide,
            show (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 = 1 by decide] using h21)
          (by simpa [show (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 = 1 by decide]
            using h01)
          (by simpa [show (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 1 = 2 by decide,
            show (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 = 1 by decide] using b2)
          (by simpa [show (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 1 = 2 by decide]
            using b3)
      · push Not at hr
        refine tII (Equiv.swap 0 1) (by decide) (by simpa using h01) (by simpa using h21)
          (by simpa using hr) ?_
        rw [Equiv.swap_apply_right]
        intro r hr2
        -- `gr F₂ = r gr F₀` with `r ≥ 2` contradicts 3.3(ii)
        have p0 := hF.gr_pos 0
        have p2 := hF.gr_pos 2
        have hr' : (2 : ℝ) ≤ r := by
          have h0' : r ≠ 0 := by rintro rfl; simp at hr2; linarith
          have h1' : r ≠ 1 := by rintro rfl; exact a4 (by simpa using hr2)
          exact_mod_cast (by omega : 2 ≤ r)
        have hgq : gr q ≤ gr (F 0) := by
          have := gr_sub_le (F 0 + q) (F 0)
          rw [add_sub_cancel_left] at this
          exact this.trans (max_le hle le_rfl)
        have h02 : 2 * gr (F 0) ≤ gr (F 2) := by rw [hr2]; nlinarith
        have hcan : ¬ Formal (F 2) (F 1) q := fun h =>
          not_formal_of_not_mem a1 (by linarith) (formal_symm h)
        obtain ⟨s, _, _, _, hlo, h3⟩ := I.l33 hF.i12.symm (by rwa [gen_symm, ← others_0]) hcan h21
            (by linarith) (by
          intro l hl
          exact hr (l * r) (by rw [hl, hr2]; push_cast; ring))
        have hs3 := h3 (by linarith)
        subst hs3
        have := gr2_pos hF.i12.symm
        push_cast at hlo
        linarith
    · -- the maximum is `F₂`
      have h12 : gr (F 0) < gr (F 2) := h01.trans h21
      exact tIII (Equiv.swap 0 2) (by decide)
        (by rwa [show (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 1 = 1 by decide])
        (by simpa [show (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 1 = 1 by decide] using h21)
        (by simpa using h12)
        (by simpa [show (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 1 = 1 by decide] using a2)
        (by simpa [show (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 1 = 1 by decide] using a3)
  · rcases lt_or_gt_of_ne a4 with h20 | h20
    · exact tII 1 rfl h01 h20 a3 a2
    · exact tIII (Equiv.swap 0 2) (by decide)
        (by rwa [show (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 1 = 1 by decide])
        (by simpa [show (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 1 = 1 by decide]
          using h01.trans h20)
        (by simpa using h20)
        (by simpa [show (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 1 = 1 by decide] using a2)
        (by simpa [show (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 1 = 1 by decide] using a3)

lemma exists_perm : ∀ t m : Fin 3, t ≠ m → ∃ σ : Equiv.Perm (Fin 3), σ 0 = t ∧ σ 2 = m := by
  decide

lemma step_6_2 (I : Inputs k) (hA : ClassA F) (hB : Below k (grT F))
    (h63 : ∀ F' : Fin 3 → P k, ClassA F' → grT F' ≤ grT F → ∀ s δ, H61 F' s δ → InI F' 2) :
    Stable F := by
  refine stable_of_le hA fun t q hq hle => ?_
  have hF := hA.indep3
  rcases le_or_gt (grT F) weightSum with hW | hW
  · exact .base (indep3_move hF hq) (by rw [grT_move]; linarith)
  by_cases ht : InI F t
  · exact claim_1 hB ht hq
  by_cases hm : ∃ m, InI F m
  · obtain ⟨m, hm⟩ := hm
    obtain ⟨σ, rfl, rfl⟩ := exists_perm t m (fun h => ht (h ▸ hm))
    have := step_index_zero I (F := F ∘ σ) (q := q) (hA.perm σ) (by rwa [grT_perm])
      (by rwa [grT_perm]) ((inI_perm σ F 2).mpr hm) (by rwa [others_perm]) hle
    rwa [move_perm, ClassA.perm_iff] at this
  · rcases hA.inv hW with h | ⟨σ, G, hQ, hG⟩
    · exact absurd h hm
    · have := claim_2 I hQ hG (i := σ.symm t) (q := q) (by simpa [others_perm] using hq)
        (by simpa using hle) (fun _ hT => hm ⟨σ 2, (inI_perm σ F 2).mp
          (lemma_T I (by rwa [grT_perm]) hQ hG hT)⟩)
      rwa [move_perm, σ.apply_symm_apply, ClassA.perm_iff] at this

/-- 6.2 and 6.3 in every degree, by simultaneous induction. -/
theorem stable_of_classA (I : Inputs k) : ∀ F : Fin 3 → P k, ClassA F → Stable F := by
  intro F
  induction F using wf_grT.induction with
  | _ F ih =>
    intro hA
    have hB : Below k (grT F) := fun G hG hlt => ih G hlt hG
    exact step_6_2 I hA hB fun F' hF' hle s δ h =>
      step_6_3 I hF' (fun G hG hlt => hB G hG (hlt.trans_le hle)) h

end Induct
end NagataWild
