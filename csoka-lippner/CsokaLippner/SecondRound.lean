/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import CsokaLippner.FamilyGrowth
public import CsokaLippner.SecondRoundStep
public import CsokaLippner.Recurrence

@[expose] public section

/-!
# The second round

The proof of Theorem 4.1 in Section 4.6, with cardinalities. The invariant is
`|X_n| + |B_n| + ½ ∑ f_n(x)`.
-/

namespace CsokaLippner
open Classical
variable {V : Type*} [Fintype V] {G M : SimpleGraph V} {S R : Set V} {X : ℕ → Set V} {d n s : ℕ}
  {x v : V} {c₀ : ℝ}

/-- The family of `x` is small: `max(s, 2) · |F_n(x)| < N`, where `s = |S|`. -/
def IsSmall (G M : SimpleGraph V) (S : Set V) (X : ℕ → Set V) (s n : ℕ) (x : V) : Prop :=
  max s 2 * (family G M S X n x).ncard < Fintype.card V

/-- The number `f_n(x)` of **Definition 4.24**: the previous moments at which the family of `x` is
small and active. -/
noncomputable def fCount (G M : SimpleGraph V) (S : Set V) (X : ℕ → Set V) (d s n : ℕ)
    (x : V) : ℕ :=
  ((Finset.range n).filter fun r => Active G M S X d x r ∧
      (IsTough G M S X r x ∧ IsSmall G M S X s r x)).card

lemma fCount_succ : fCount G M S X d s (n+1) x = fCount G M S X d s n x +
    if x ∈ {x | IsTough G M S X n x ∧ IsSmall G M S X s n x ∧ Active G M S X d x n} then 1
        else 0 := by
  unfold fCount
  rw [Finset.range_add_one, Finset.filter_insert]
  simp only [Set.mem_ofPred_eq]
  by_cases h : Active G M S X d x n ∧ IsTough G M S X n x ∧ IsSmall G M S X s n x
  · rw [ite_eq_left h, ite_eq_left ⟨h.2.1, h.2.2, h.1⟩, Finset.card_insert_of_notMem (by simp)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.2.2, h'.1, h'.2.1⟩]; rfl

/-- If the family of `x` is dormant, more edges leave it for the outside of `B_n ∪ {x}` than for
`x`. -/
lemma dormant_family_edges (H : Process G M S X fun _ => ∅) (hreg : IsRegular G d)
    (hx : IsTough G M S X n x)
    (ha : ¬ Active G M S X d x n) :
    ed G {x} (family G M S X n x) + 1 ≤ ed G (family G M S X n x) (BothSet G M S X n ∪ {x})ᶜ := by
  obtain ⟨m, i, hc⟩ := H.exists_counter (d := d) hx
  have h1 : d < leavingEdges G M S X (FX G M S X x m i) n := by
    by_contra h
    exact ha ⟨m, i, hc, n, hc.le, le_rfl, not_lt.1 h⟩
  have hFB := H.claim_4_12 hx
  have hsub := H.claim_4_21 hc hx
  have hxB := H.tough_not_bothSet hx
  set F := family G M S X n x
  set B := BothSet G M S X n
  have h2 : leavingEdges G M S X (FX G M S X x m i) n ≤ ed G {x} Bᶜ + ed G F (B ∪ {x})ᶜ := by
    unfold leavingEdges forbiddenEdges ed
    refine (Finset.card_le_card fun e he => ?_).trans (Finset.card_union_le _ _)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at he ⊢
    obtain ⟨⟨h3, h4, h5⟩, h6⟩ := he
    have h6' : e.2 ∉ B := h6
    by_cases h7 : e.1 = x
    · exact Or.inl ⟨h7, h6', h5⟩
    · refine Or.inr ⟨hsub ⟨h3, h7⟩, ?_, h5⟩
      rintro (h | h)
      · exact h6' h
      · exact h4 (Eq.symm h ▸ mem_FX i)
  have h3 : ed G {x} F + ed G {x} Bᶜ ≤ d := by
    have : Disjoint F Bᶜ := Set.disjoint_left.2 fun v hv h => h (hFB hv)
    rw [← ed_union_right this]
    simpa using hreg.le_left {x} (F ∪ Bᶜ)
  omega

lemma TT_le (H : Process G M S X fun _ => ∅) : (TT G M S X n).ncard ≤
    (BothSet G M S X n).ncard := by
  refine le_trans ?_ (ncard_sum_family (TT G M S X n) (fun x => family G M S X n x)
    (fun x hx => H.claim_4_12 hx) (fun x hx y hy hxy => H.claim_4_14 hx hy hxy))
  rw [ncard_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases h : x ∈ TT G M S X n
  · rw [ite_eq_left h, ite_eq_left h]
    obtain ⟨b, hb, hxb⟩ := h.2.1
    exact Nat.one_le_iff_ne_zero.2 ((Set.ncard_pos (Set.toFinite _)).2
        ⟨b, H.claim_4_11 h hb hxb⟩).ne'
  · rw [ite_eq_right h, ite_eq_right h]

/-- Families are disjoint, hence `N |TB| ≤ max(s, 2) |B|`. -/
lemma TB_le (H : Process G M S X fun _ => ∅) :
    Fintype.card V * {x | IsTough G M S X n x ∧ ¬ IsSmall G M S X s n x}.ncard ≤
      max s 2 * (BothSet G M S X n).ncard := by
  set I := {x | IsTough G M S X n x ∧ ¬ IsSmall G M S X s n x}
  refine le_trans ?_ (Nat.mul_le_mul_left _ (ncard_sum_family I (fun x => family G M S X n x)
    (fun x hx => H.claim_4_12 hx.1) (fun x hx y hy hxy => H.claim_4_14 hx.1 hy.1 hxy)))
  rw [ncard_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases h : x ∈ I
  · rw [ite_eq_left h, ite_eq_left h, mul_one]; exact not_lt.1 h.2
  · rw [ite_eq_right h, ite_eq_right h]; simp

/-- If `f(x)` grows between `n` and `n + k`, then `x` entered `B` or was still tough at time
`n + k - 1`. -/
lemma card_fCount_lt_le (H : Process G M S X fun _ => ∅) {k : ℕ}
    (hL : ∀ j < n + k, NoShortAugmenting G M S X j) :
    {x | fCount G M S X d s n x < fCount G M S X d s (n+k) x}.ncard ≤
      ((BothSet G M S X (n+k)).ncard - (BothSet G M S X n).ncard) +
      min (BothSet G M S X (n+k)).ncard (Fintype.card V - (BothSet G M S X (n+k)).ncard) := by
  set D := {x | fCount G M S X d s n x < fCount G M S X d s (n+k) x}
  have h1 : D ⊆ (BothSet G M S X (n+k) \ BothSet G M S X n) ∪
      (TT G M S X (n+k-1) \ BothSet G M S X (n+k)) := by
    intro x hx
    have : ∃ r, n ≤ r ∧ r < n + k ∧ IsTough G M S X r x := by
      by_contra hcon
      push Not at hcon
      refine absurd (show fCount G M S X d s (n+k) x ≤ fCount G M S X d s n x from
        Finset.card_le_card fun r hr => ?_) (not_le.2 hx)
      simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
      refine ⟨?_, hr.2⟩
      by_contra h
      exact hcon r (not_lt.1 h) hr.1 hr.2.2.1
    obtain ⟨r, hr1, hr2, hr⟩ := this
    by_cases hB : x ∈ BothSet G M S X (n+k)
    · exact Or.inl ⟨hB, fun h => H.tough_not_bothSet hr (H.bothSet_mono hr1 h)⟩
    · right
      refine ⟨?_, hB⟩
      have hnH : ¬ IsHead G M S X (n+k-1+1) x := by
        intro h
        rcases hr.1 with h' | h'
        · exact (hL (n+k-1) (by omega)).noS x h' h
        · rw [show n+k-1+1 = n+k by omega] at h
          exact hB ⟨h, H.isTail_mono hr2.le h'.1⟩
      obtain ⟨b, hb, hxb⟩ := hr.2.1
      exact ⟨Process.IsTough.tailSet_mono H hr.1 (by omega)
          (fun h => hnH (H.isHead_mono (by omega) h)),
        ⟨b, H.bothSet_mono (by omega) hb, hxb⟩, hnH⟩
  refine (Set.ncard_le_ncard h1 (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans ?_)
  rw [Set.ncard_sdiff (H.bothSet_mono (Nat.le_add_right n k))]
  refine Nat.add_le_add_left (le_min ?_ ?_) _
  · exact (Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _)).trans
      ((TT_le H).trans (Set.ncard_le_ncard (H.bothSet_mono (by omega)) (Set.toFinite _)))
  · rw [← Nat.card_eq_fintype_card, ← Set.ncard_compl]
    exact Set.ncard_le_ncard (fun v hv => hv.2) (Set.toFinite _)

/-- The absence of augmenting paths of length at most `2n + 1`, in the form used above. -/
lemma noShortAugmenting_of (H : Process G M S X fun _ => ∅)
    (hcov : ∀ v, (∀ w, ¬ M.Adj v w) → v ∈ S ∪ R)
    (hno : ∀ l ≤ 2*n+1, l % 2 = 1 → ∀ u ∈ S, ∀ v ∈ S ∪ R, ¬ AltReach G M 0 Set.univ u v l) :
    NoShortAugmenting G M S X n where
  noS := by
    rintro v hv ⟨l, h1, h2, u, hu, h3⟩
    exact hno l (by omega) h2 u hu v (Or.inl hv) (h3.mono (Set.subset_univ _))
  mate := by
    intro u hu o ho huo
    by_contra hcon
    push Not at hcon
    have hP : ∃ l ≤ 2*n, l % 2 = 0 ∧ ∃ s ∈ S, AltReach G M 0 (X n) s u l := by
      rcases hu with h | h
      · obtain ⟨h1, h2, h3⟩ := H.ell_spec h; exact ⟨_, h2, h1, h3⟩
      · obtain ⟨l, h1, _, h2, h3⟩ := h.2; exact ⟨l, h1, h2, h3⟩
    obtain ⟨l, h1, h2, t, ht, h3⟩ := hP
    have hnM : ¬ M.Adj u o := fun h => hcon u h.symm
    refine hno (l+1) (by omega) (by omega) t ht o (hcov o hcon)
      ((h3.glue (AltReach.edge (M := M) (A := {u, o}) huo (by simp only [hnM, false_iff]; omega)
        (by simp) (by simp)) ?_).mono (Set.subset_univ _))
    rintro v hv (rfl | rfl)
    · rfl
    · exact absurd hv ho

/-- **The second round** (Section 4.6). If `S` and `R` are two halves of the free vertices, there is
a short augmenting path. -/
theorem second_round (hc : 0 < c₀) (hc1 : c₀ ≤ 1) (hd : 3 ≤ d)
    (hreg : IsRegular G d) (hexp : IsExpander G c₀) (H : Process G M S X fun _ => ∅)
    (hSR : Disjoint S R) (hR : ∀ v ∈ R, ∀ w, ¬ M.Adj v w)
    (hcov : ∀ v, (∀ w, ¬ M.Adj v w) → v ∈ S ∪ R) (hs : S.ncard = s) (hr : R.ncard = s) (hs1 : 1 ≤ s)
    (Λ : ℝ) (hΛ : ∀ n x, (fCount G M S X d s n x : ℝ) ≤ Λ) (K : ℕ)
    (hK : 4 * d * (1 + 4 * Λ) < K * (c₀ / (4 * d * (d + 1)) * c₀)) :
    ∃ l ≤ 2 * totalTime (s / (2 * Fintype.card V)) c₀ d K, l % 2 = 1 ∧
      ∃ u ∈ S, ∃ v ∈ S ∪ R, AltReach G M 0 Set.univ u v l := by
  by_contra hcon
  push Not at hcon
  set N := Fintype.card V with hN
  set T := totalTime (s / (2 * N)) c₀ d K with hT
  have hL : ∀ j < T, NoShortAugmenting G M S X j := fun j hj => noShortAugmenting_of H hcov
    fun l hl h2 u hu v hv => hcon l (by omega) h2 u hu v hv
  have hsN : 2 * s ≤ N := by
    have := Set.ncard_le_card (S ∪ R)
    rw [Set.ncard_union_eq hSR (Set.toFinite _) (Set.toFinite _), Nat.card_eq_fintype_card] at this
    omega
  have hXR : ∀ n, (X n).ncard + s ≤ N := by
    intro n
    have h1 : Disjoint (X n) R := Set.disjoint_left.2 fun v hv hvR => by
      rcases H.reach hv with h | ⟨w, hw, _⟩
      · exact Set.disjoint_left.1 hSR h hvR
      · exact hR v hvR w hw
    have := Set.ncard_le_card (X n ∪ R)
    rw [Set.ncard_union_eq h1 (Set.toFinite _) (Set.toFinite _), Nat.card_eq_fintype_card] at this
    omega
  have hBX : ∀ n, (BothSet G M S X n).ncard ≤ (X n).ncard := fun n =>
    Set.ncard_le_ncard Process.bothSet_sub (Set.toFinite _)
  have hXm : ∀ {a b}, a ≤ b → (X a).ncard ≤ (X b).ncard := fun h =>
    Set.ncard_le_ncard (H.mono h) (Set.toFinite _)
  have hBm : ∀ {a b}, a ≤ b → (BothSet G M S X a).ncard ≤ (BothSet G M S X b).ncard := fun h =>
    Set.ncard_le_ncard (H.bothSet_mono h) (Set.toFinite _)
  have hNp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsp : (0:ℝ) < s := by exact_mod_cast hs1
  have hdr : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hsN' : 2 * (s:ℝ) ≤ N := by exact_mod_cast hsN
  have hXR' : ∀ n, ((X n).ncard : ℝ) + s ≤ N := fun n => by exact_mod_cast hXR n
  have hBX' : ∀ n, ((BothSet G M S X n).ncard : ℝ) ≤ (X n).ncard := fun n => by exact_mod_cast hBX n
  set η := c₀ / (4 * d * (d+1)) with hη
  have hηp : 0 < η := by positivity
  have e1 : η * (4 * d * (d+1)) = c₀ := by rw [hη]; field_simp
  have hη1 : η ≤ 1 / (2 * (d+1)) := by
    rw [le_div_iff₀ (by positivity)]
    have : 0 ≤ η * (2 * (d+1)) := by positivity
    nlinarith
  have hη2 : η ≤ c₀ / (4 * d) := by
    rw [le_div_iff₀ (by positivity)]
    have : 0 ≤ η * (4*d) := by positivity
    nlinarith
  have hη8 : η ≤ 1/8 := hη1.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  -- Expansion, for densities.
  have hexp' : ∀ A : Set V, c₀ * ((A.ncard : ℝ)/N * (1 - A.ncard/N)) ≤ (ed G A Aᶜ : ℝ)/N := by
    intro A
    have := hexp A
    rw [← hN] at this
    rw [le_div_iff₀ hNp]
    refine le_trans (le_of_eq ?_) this
    field_simp
  let φ : ℕ → ℝ := fun n => ((∑ x, fCount G M S X d s n x : ℕ) : ℝ) / N
  have hΛ0 : 0 ≤ Λ := by
    obtain ⟨v, _⟩ := (Set.ncard_pos (Set.toFinite S)).1 (by omega)
    exact (Nat.cast_nonneg _).trans (hΛ 0 v)
  refine recurrence_false (fun n => (X n).ncard / N) (fun n => (BothSet G M S X n).ncard / N) φ
    c₀ η d Λ (s / (2*N)) K hc hc1 hηp hη8 hdr hΛ0 (by positivity)
    (by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith) hK
    (fun a b h => div_le_div_of_nonneg_right (by exact_mod_cast hXm h) hNp.le)
    (fun a b h => div_le_div_of_nonneg_right (by exact_mod_cast hBm h) hNp.le)
    (fun n => by positivity)
    (fun n => div_le_div_of_nonneg_right (hBX' n) hNp.le) ?_ ?_ ?_ ?_ ?_
  · rw [H.zero, hs, div_le_div_iff₀ (by positivity) hNp]; nlinarith
  · intro n
    rw [le_sub_iff_add_le, ← mul_div_mul_left _ (N:ℝ) (two_ne_zero' ℝ), ← add_div,
      div_le_one (by positivity)]
    linarith [hXR' n]
  · -- The inequality that replaces (12).
    intro m hm
    have hg := degree_balance H hreg (hL m hm)
    have h7 := inequality_7 H hreg (small := IsSmall G M S X s m)
        (Act := fun x => Active G M S X d x m)
      (fun x hx _ ha => dormant_family_edges H hreg hx ha)
    have hTB := TB_le H (s := s) (n := m)
    rw [← hN] at hTB
    set B := BothSet G M S X m with hB
    set B' := BothSet G M S X (m+1) with hB'
    set tb := {x | IsTough G M S X m x ∧ ¬ IsSmall G M S X s m x}.ncard
    set te := {x | IsTough G M S X m x ∧ IsSmall G M S X s m x ∧
        Active G M S X d x m}.ncard with hte
    set Y := ed G B (Bᶜ \ TT G M S X m)
    set E := ed G B (TT G M S X m)
    have hφ : φ (m+1) - φ m = te / N := by
      have : ∑ x, fCount G M S X d s (m+1) x = ∑ x, fCount G M S X d s m x + te := by
        simp only [fCount_succ, Finset.sum_add_distrib]; rw [hte, ncard_sum]
        congr!
      simp only [φ, this]; push_cast; ring
    have hbB : ed G B Bᶜ = Y + E := by
      have hsub : TT G M S X m ⊆ Bᶜ := fun x hx => H.tough_not_bothSet hx
      rw [← ed_union_right Set.disjoint_sdiff_left, Set.sdiff_union_of_subset hsub]
    have cX := hXm (Nat.le_succ m)
    have cB := hBm (Nat.le_succ m)
    rw [← hB, ← hB'] at cB
    have hBN : B.ncard + s ≤ N := (Nat.add_le_add_right (hBX m) s).trans (hXR m)
    have hTBs : tb ≤ s := by
      rcases Nat.lt_or_ge s 2 with h | h
      · obtain rfl : s = 1 := by omega
        by_contra h'
        have : N * 2 ≤ N * tb := Nat.mul_le_mul_left _ (by omega)
        simp only [show max 1 2 = 2 from rfl] at hTB
        omega
      · rw [max_eq_left h] at hTB
        have : N * tb ≤ N * s := hTB.trans (by
            rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega))
        exact Nat.le_of_mul_le_mul_left this (by omega)
    have hbXlow : c₀ / 2 * tb ≤ (ed G (X m) (X m)ᶜ : ℝ) := by
      refine le_trans ?_ (hexp (X m))
      rw [← hN, le_div_iff₀ hNp]
      have a1 : (N:ℝ) * tb ≤ 2 * s * B.ncard := by
        have : N * tb ≤ 2 * s * B.ncard := hTB.trans (Nat.mul_le_mul_right _ (by omega))
        exact_mod_cast this
      have a2 : (B.ncard : ℝ) * s ≤ (X m).ncard * (N - (X m).ncard) :=
        mul_le_mul (hBX' m) (by linarith [hXR' m]) hsp.le (Nat.cast_nonneg _)
      calc c₀ / 2 * tb * N = c₀ / 2 * (N * tb) := by ring
        _ ≤ c₀ / 2 * (2 * s * B.ncard) := mul_le_mul_of_nonneg_left a1 (by positivity)
        _ = c₀ * (B.ncard * s) := by ring
        _ ≤ c₀ * ((X m).ncard * (N - (X m).ncard)) := mul_le_mul_of_nonneg_left a2 hc.le
        _ = _ := by ring
    have hb := weighted_balance d c₀ η (ed G (X m) (X m)ᶜ) (ed G B Bᶜ) Y E
      (2 * d * ((X (m+1)).ncard - (X m).ncard) + 2 * d * (B'.ncard - B.ncard)) s tb te
      ((X (m+1)).ncard - (X m).ncard) (B'.ncard - B.ncard) hdr hηp hη1 hη2
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by
        have : ((d:ℝ)+1) * E ≤ (d+1) * d * (tb + te) + d * Y := by exact_mod_cast h7
        rw [← mul_le_mul_iff_right₀ (show (0:ℝ) < d+1 by positivity)]
        refine this.trans (le_of_eq ?_)
        field_simp) (by exact_mod_cast hbB) (by
        rw [hs] at hg
        have : ((ed G (X m) (X m)ᶜ : ℕ) : ℝ) + d * s + Y ≤
            2 * d * (((X (m+1)).ncard - (X m).ncard : ℕ) : ℝ) +
            2 * d * ((B'.ncard - B.ncard : ℕ) : ℝ) + E := by exact_mod_cast hg
        rw [Nat.cast_sub cX, Nat.cast_sub cB] at this
        linarith) le_rfl
      (sub_nonneg.2 (by exact_mod_cast cX)) (sub_nonneg.2 (by exact_mod_cast cB))
      (by exact_mod_cast hTBs) hbXlow
    rw [hφ]
    have x1 := hexp' (X m)
    have x2 := mul_le_mul_of_nonneg_left (hexp' B) hηp.le
    have x3 := div_le_div_of_nonneg_right hb hNp.le
    calc _ ≤ ((ed G (X m) (X m)ᶜ : ℝ) / 2 + η * ed G B Bᶜ) / N := by
          rw [add_div, mul_div_assoc, div_right_comm]; nlinarith
      _ ≤ _ := x3
      _ = _ := by field_simp
  · -- The number of vertices at which `f` grows.
    intro n k hk
    have hD := card_fCount_lt_le H (n := n) (k := k) (d := d) (s := s) (fun j hj => hL j (by omega))
    set D := {x | fCount G M S X d s n x < fCount G M S X d s (n+k) x}
    have hBN : (BothSet G M S X (n+k)).ncard ≤ N := by have := hBX (n+k); have := hXR (n+k); omega
    have hsum : ((∑ x, fCount G M S X d s (n+k) x : ℕ) : ℝ) - (∑ x, fCount G M S X d s n x : ℕ) ≤
        Λ * D.ncard := by
      rw [ncard_sum]
      push_cast
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases h : x ∈ D
      · rw [ite_eq_left h, mul_one]
        linarith [hΛ (n+k) x, (Nat.cast_nonneg (fCount G M S X d s n x) : (0:ℝ) ≤ _)]
      · rw [ite_eq_right h, mul_zero, sub_nonpos]; exact_mod_cast not_lt.1 h
    have hD' : (D.ncard : ℝ) ≤ ((BothSet G M S X (n+k)).ncard - (BothSet G M S X n).ncard) +
        min ((BothSet G M S X (n+k)).ncard : ℝ) (N - (BothSet G M S X (n+k)).ncard) := by
      rw [← Nat.cast_sub (hBm (Nat.le_add_right n k)), ← Nat.cast_sub hBN, ← Nat.cast_min]
      exact_mod_cast hD
    have h1 : min (((BothSet G M S X (n+k)).ncard : ℝ)/N) (1 - (BothSet G M S X (n+k)).ncard/N) =
        min ((BothSet G M S X (n+k)).ncard : ℝ) (N - (BothSet G M S X (n+k)).ncard) / N := by
      rw [← min_div_div_right hNp.le, sub_div, div_self hNp.ne']
    simp only [φ]
    rw [h1, ← sub_div, ← sub_div, ← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hsum.trans (mul_le_mul_of_nonneg_left hD' hΛ0)) hNp.le
  · -- The initial phase, while `B` is small.
    intro m hm hb
    have hg := degree_balance H hreg (hL m hm)
    have h7 := inequality_7 H hreg (small := IsSmall G M S X s m)
        (Act := fun x => Active G M S X d x m)
      (fun x hx _ ha => dormant_family_edges H hreg hx ha)
    have hTTB := TT_le H (n := m)
    have cX : (X m).ncard ≤ (X (m+1)).ncard := hXm (Nat.le_succ m)
    have cB : (BothSet G M S X m).ncard ≤ (BothSet G M S X (m+1)).ncard := hBm (Nat.le_succ m)
    have hsplit : {x | IsTough G M S X m x ∧ ¬ IsSmall G M S X s m x}.ncard +
        {x | IsTough G M S X m x ∧ IsSmall G M S X s m x ∧ Active G M S X d x m}.ncard ≤
        (TT G M S X m).ncard := by
      rw [← Set.ncard_union_eq (Set.disjoint_left.2 fun x (h : _ ∧ ¬ IsSmall G M S X s m x)
        (h' : _ ∧ IsSmall G M S X s m x ∧ _) => h.2 h'.2.1)
        (Set.toFinite _) (Set.toFinite _)]
      exact Set.ncard_le_ncard (Set.union_subset
        (fun x (h : IsTough G M S X m x ∧ _) => h.1) (fun x (h : IsTough G M S X m x ∧ _) => h.1))
        (Set.toFinite _)
    have hb' : 2 * (BothSet G M S X (m+1)).ncard ≤ s := by
      have h1 : ((BothSet G M S X (m+1)).ncard : ℝ) / N ≤ s / (2*N) := hb
      rw [div_le_div_iff₀ hNp (by positivity)] at h1
      have : (2:ℝ) * (BothSet G M S X (m+1)).ncard ≤ s := by nlinarith
      exact_mod_cast this
    set tb := {x | IsTough G M S X m x ∧ ¬ IsSmall G M S X s m x}.ncard
    set te := {x | IsTough G M S X m x ∧ IsSmall G M S X s m x ∧ Active G M S X d x m}.ncard
    set Y := ed G (BothSet G M S X m) ((BothSet G M S X m)ᶜ \ TT G M S X m)
    set E := ed G (BothSet G M S X m) (TT G M S X m)
    have h8 : E ≤ d * (BothSet G M S X m).ncard + Y := by
      have : d * (tb + te) ≤ d * (BothSet G M S X m).ncard :=
          Nat.mul_le_mul_left _ (hsplit.trans hTTB)
      have : (d+1) * E ≤ (d+1) * (d * (BothSet G M S X m).ncard + Y) := by nlinarith
      exact Nat.le_of_mul_le_mul_left this (by omega)
    rw [hs] at hg
    have h9 : ed G (X m) (X m)ᶜ ≤ 2 * d * ((X (m+1)).ncard - (X m).ncard) := by
      have h10 : 2 * d * ((BothSet G M S X (m+1)).ncard - (BothSet G M S X m).ncard) +
          d * (BothSet G M S X m).ncard ≤ d * s := by
        have : 2 * ((BothSet G M S X (m+1)).ncard - (BothSet G M S X m).ncard) +
            (BothSet G M S X m).ncard ≤ s := by
          omega
        have := Nat.mul_le_mul_left d this
        rw [Nat.mul_add] at this
        rw [mul_comm 2 d, mul_assoc]; exact this
      omega
    have h9' : (ed G (X m) (X m)ᶜ : ℝ) ≤ 2 * d * ((X (m+1)).ncard - (X m).ncard) := by
      rw [← Nat.cast_sub cX]; exact_mod_cast h9
    refine (hexp' (X m)).trans ((div_le_div_of_nonneg_right h9' hNp.le).trans (le_of_eq ?_))
    field_simp

end CsokaLippner
