/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import CsokaLippner.EdgeCounts

@[expose] public section

/-!
# One step of the first round

The inequality that proves Proposition 4.19, when the process starts from one vertex.
-/

namespace CsokaLippner
open Classical in
/-- The number of edges that leave `X` and are not in `E`. -/
noncomputable def allowedEdges {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Set V)
    (E : Set (V × V)) : ℕ :=
  ((Finset.univ : Finset (V × V)).filter fun e =>
    (e.1 ∈ X ∧ e.2 ∈ Xᶜ ∧ G.Adj e.1 e.2) ∧ e ∉ E).card
open Classical in
/-- The number of edges that leave `X` and are in `E`. -/
noncomputable def forbiddenEdges {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Set V)
    (E : Set (V × V)) : ℕ :=
  ((Finset.univ : Finset (V × V)).filter fun e =>
    (e.1 ∈ X ∧ e.2 ∈ Xᶜ ∧ G.Adj e.1 e.2) ∧ e ∈ E).card

variable {V : Type*} [Fintype V] {G M : SimpleGraph V} {X : ℕ → Set V}
  {E : ℕ → Set (V × V)} {d k K : ℕ} {x₀ : V}

lemma allowed_add_forbidden (Y : Set V) (F : Set (V × V)) : allowedEdges G Y F +
    forbiddenEdges G Y F = ed G Y Yᶜ := by
  classical
  unfold allowedEdges forbiddenEdges ed
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    tauto
  · rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h1.2 h2.2

/-- `TB`: the tough vertices whose family has at least `K` vertices. -/
def TB (G M : SimpleGraph V) (S : Set V) (X : ℕ → Set V) (K k : ℕ) : Set V :=
  {t | IsTough G M S X k t ∧ K ≤ (family G M S X k t).ncard}
/-- `TE`: the tough vertices with a smaller family that is expanding. -/
def TE (G M : SimpleGraph V) (S : Set V) (X : ℕ → Set V) (K k : ℕ) : Set V :=
  {t | Expanding G M S X K k t}

namespace Process
variable (H : Process G M {x₀} X E)
include H

omit H [Fintype V] in
lemma not_isHead_root : ¬ IsHead G M {x₀} X k x₀ := by
  rintro ⟨l, _, h1, s, hs, h2⟩
  obtain rfl : s = x₀ := hs
  exact h2.ne (by omega) rfl

/-- Families are disjoint, hence `K |TB| ≤ |B|`. -/
lemma TB_card : K * (TB G M {x₀} X K k).ncard ≤ (BothSet G M {x₀} X k).ncard := by
  classical
  have h : ∑ t ∈ Finset.univ.filter (· ∈ TB G M {x₀} X K k),
      (Finset.univ.filter (· ∈ family G M {x₀} X k t)).card ≤
      (Finset.univ.filter (· ∈ BothSet G M {x₀} X k)).card := by
    rw [← Finset.card_biUnion]
    · refine Finset.card_le_card fun v hv => ?_
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      obtain ⟨t, ht, hv⟩ := hv
      exact H.claim_4_12 ht.1 hv
    · intro t ht u hu htu
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ht hu
      rw [Function.onFun, Finset.disjoint_left]
      intro v h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact Set.disjoint_left.1 (H.claim_4_14 ht.1 hu.1 htu) h1 h2
  rw [ncard_filter] at h
  refine le_trans ?_ h
  rw [mul_comm, ← ncard_filter (A := TB G M {x₀} X K k), ← smul_eq_mul]
  refine Finset.card_nsmul_le_sum _ _ _ fun t ht => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
  rw [ncard_filter]; exact ht.2

/-- Inequality (2) of the article: the edges between `t` and its family are fewer than those that
leave the family for `H`, for the vertices of `T ∪ S` that are not tough, or for the outside. -/
lemma dormant_edges (hreg : IsRegular G d) (hadm : IsAdmissible G d)
    (hhalf : 2 * (X k).ncard ≤ Fintype.card V) {t : V} (ht : IsTough G M {x₀} X k t)
    (hK : (family G M {x₀} X k t).ncard < K) (hE : ¬ Expanding G M {x₀} X K k t) :
    ed G {t} (BothSet G M {x₀} X k) ≤ ed G (family G M {x₀} X k t)
      (HeadSet G M {x₀} X k ∪ {u | u ∈ TailSet G M {x₀} X k ∧ ¬ IsTough G M {x₀} X k u} ∪
          (X k)ᶜ) := by
  classical
  set F := family G M {x₀} X k t with hF
  have hFB : F ⊆ BothSet G M {x₀} X k := H.claim_4_12 ht
  have htF : t ∉ F := IsDescendent.not_mem (IsDescendent.sub_family k t)
  have hdis : Disjoint {t} F := by simpa using htF
  have hQX : {t} ∪ F ⊆ X k :=
    Set.union_subset (by simpa using H.tailSet_sub ht.1) (hFB.trans bothSet_sub)
  have hcard : ({t} ∪ F).ncard = 1 + F.ncard := by
    rw [Set.ncard_union_eq hdis (Set.toFinite _) (Set.toFinite _), Set.ncard_singleton]
  have heven : Even F.ncard := even_of_matched H.matching fun v hv => by
    obtain ⟨w, hw⟩ := isTail_matched (hFB hv).2
    exact ⟨w, H.family_partner hv hw, hw⟩
  have hpos : 0 < F.ncard := by
    obtain ⟨b, hb, htb⟩ := ht.2.1
    exact (Set.ncard_pos (Set.toFinite _)).2 ⟨b, H.claim_4_11 ht hb htb⟩
  have hle := Set.ncard_le_ncard hQX (Set.toFinite _)
  obtain ⟨r, hr⟩ := heven
  have hcut := hadm ({t} ∪ F) ⟨r, by omega⟩ (by omega) (by omega)
  have h1 : ed G {t} (BothSet G M {x₀} X k) ≤ ed G {t} F := ed_mono fun u hu v hv huv => by
    obtain rfl : u = t := hu
    exact ⟨rfl, H.claim_4_11 ht hv huv⟩
  have h2 : ed G {t} F + ed G {t} ({t} ∪ F)ᶜ ≤ d := by
    rw [← hreg t, ← ed_union_right]
    · exact ed_mono fun u hu v _ _ => ⟨hu, trivial⟩
    · rw [Set.disjoint_left]; intro v h h'; exact h' (Or.inr h)
  have h3 := ed_union_le_left (G := G) (A := {t}) (B := F) (C := ({t} ∪ F)ᶜ)
  have h4 : ed G F ({t} ∪ F)ᶜ ≤ ed G F
      (HeadSet G M {x₀} X k ∪ {u | u ∈ TailSet G M {x₀} X k ∧ ¬ IsTough G M {x₀} X k u} ∪
          (X k)ᶜ) := by
    refine ed_mono fun u hu v hv huv => ⟨hu, ?_⟩
    by_cases hvX : v ∈ X k
    · by_cases h5 : v ∈ TailSet G M {x₀} X k
      · by_cases h6 : IsTough G M {x₀} X k v
        · exact absurd (Or.inl (H.cor_4_15 ht h6 hu huv.symm)) hv
        · exact Or.inl (Or.inr ⟨h5, h6⟩)
      · by_cases h7 : IsHead G M {x₀} X k v
        · by_cases h8 : IsTail G M {x₀} X k v
          · exact absurd ⟨ht, hK, u, hu, v, ⟨h7, h8⟩, fun h => hv (Or.inr h), huv⟩ hE
          · exact Or.inl (Or.inl ⟨h7, h8⟩)
        · exfalso
          rcases H.reach hvX with h | ⟨w, hw, h | h⟩
          · exact h5 (Or.inl h)
          · exact h5 (Or.inr ⟨h, h7⟩)
          · exact h7 (H.isTail_partner h hw.symm)
    · exact Or.inr hvX
  omega

/-- One step of the proof of **Proposition 4.19**. -/
theorem step (hreg : IsRegular G d) (hadm : IsAdmissible G d)
    (hhalf : 2 * (X k).ncard ≤ Fintype.card V)
    (hfree : ∀ u ∈ X k, ∀ v ∉ X k, G.Adj u v → (u, v) ∉ E k → ∃ w, M.Adj v w)
    (hfb : forbiddenEdges G (X k) (E k) ≤ d) :
    allowedEdges G (X k) (E k) + 2 * (d * (X k).ncard) + 2 * (d * (BothSet G M {x₀} X k).ncard) ≤
      2 * (d * (X (k+1)).ncard) + 2 * (d * (BothSet G M {x₀} X (k+1)).ncard) +
      d * (TE G M {x₀} X K k).ncard + d * (TB G M {x₀} X K k).ncard := by
  classical
  set A := TailSet G M {x₀} X k with hA
  set Hh := HeadSet G M {x₀} X k with hHh
  set B := BothSet G M {x₀} X k with hB
  set B' := BothSet G M {x₀} X (k+1) with hB'
  set O := (X k)ᶜ with hO
  set TM : Set V := {u | u ∈ A ∧ ¬ IsTough G M {x₀} X k u} with hTM
  set TT : Set V := {u | IsTough G M {x₀} X k u} with hTT
  set TG : Set V := {u | IsTough G M {x₀} X k u ∧ (family G M {x₀} X k u).ncard < K ∧
    ¬ Expanding G M {x₀} X K k u} with hTG
  have hnr : ∀ {j}, ¬ IsHead G M {x₀} X j x₀ := not_isHead_root
  have hAnH : ∀ v ∈ A, ¬ IsHead G M {x₀} X k v := by
    rintro v (h | h)
    · obtain rfl : v = x₀ := h; exact hnr
    · exact h.2
  -- The partition of `X`.
  have dAH : Disjoint A Hh := Set.disjoint_left.2 fun v h h' => hAnH v h h'.1
  have dAB : Disjoint A B := Set.disjoint_left.2 fun v h h' => hAnH v h h'.1
  have dHB : Disjoint Hh B := Set.disjoint_left.2 fun v h h' => h.2 h'.2
  have hX : X k = A ∪ Hh ∪ B := by
    ext v; constructor
    · intro hv
      by_cases h7 : IsHead G M {x₀} X k v
      · by_cases h8 : IsTail G M {x₀} X k v
        · exact Or.inr ⟨h7, h8⟩
        · exact Or.inl (Or.inr ⟨h7, h8⟩)
      · refine Or.inl (Or.inl ?_)
        rcases H.reach hv with h | ⟨w, hw, h | h⟩
        · exact Or.inl h
        · exact Or.inr ⟨h, h7⟩
        · exact absurd (H.isTail_partner h hw.symm) h7
    · rintro ((h | h) | h)
      · exact H.tailSet_sub h
      · obtain ⟨_, _, _, _, _, h⟩ := h.1; exact h.right_mem
      · exact bothSet_sub h
  have dXO : Disjoint (X k) O := disjoint_compl_right
  have hdeg : ∀ C : Set V, d * C.ncard = ed G C A + ed G C Hh + ed G C B + ed G C O := by
    intro C
    rw [← hreg.univ C, ← Set.union_compl_self (X k), ed_union_right dXO, hX,
      ed_union_right (Set.disjoint_union_left.2 ⟨dAB, dHB⟩), ed_union_right dAH]
  -- `|A| = |H| + 1`.
  have hcard : A.ncard = Hh.ncard + 1 := by
    set T : Set V := {v | IsTail G M {x₀} X k v ∧ ¬ IsHead G M {x₀} X k v} with hT
    have hAT : A = {x₀} ∪ T := rfl
    have hd : Disjoint ({x₀} : Set V) T :=
      Set.disjoint_left.2 fun v h h' => H.isTail_not_S h'.1 h
    have h1 : T.ncard ≤ Hh.ncard := ncard_le_of_matched H.matching fun v hv => by
      obtain ⟨w, hw⟩ := isTail_matched hv.1
      exact ⟨w, ⟨H.isTail_partner hv.1 hw, fun h => hv.2 (H.isTail_partner h hw.symm)⟩, hw⟩
    have h2 : Hh.ncard ≤ T.ncard := ncard_le_of_matched H.matching fun v hv => by
      have hvX : v ∈ X k := by rw [hX]; exact Or.inl (Or.inr hv)
      rcases H.reach hvX with h | ⟨w, hw, _⟩
      · obtain rfl : v = x₀ := h; exact absurd hv.1 hnr
      · exact ⟨w, ⟨H.isHead_partner hv.1 hw, fun h => hv.2 (H.isHead_partner h hw.symm)⟩, hw⟩
    rw [hAT, Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _), Set.ncard_singleton]
    omega
  have dA := hdeg A
  have dH := hdeg Hh
  rw [hcard, mul_add, mul_one] at dA
  rw [ed_comm Hh A] at dH
  -- The edges between `A` and `B`.
  have hAB : ed G A B ≤ ed G TM B + (d * (TB G M {x₀} X K k).ncard +
      d * (TE G M {x₀} X K k).ncard + ed G TG B) := by
    have h1 : ed G A B ≤ ed G (TM ∪ (TB G M {x₀} X K k ∪ TE G M {x₀} X K k ∪ TG)) B := by
      refine ed_mono fun u hu v hv _ => ⟨?_, hv⟩
      by_cases h : IsTough G M {x₀} X k u
      · right
        by_cases h' : (family G M {x₀} X k u).ncard < K
        · by_cases h'' : Expanding G M {x₀} X K k u
          · exact Or.inl (Or.inr h'')
          · exact Or.inr ⟨h, h', h''⟩
        · exact Or.inl (Or.inl ⟨h, not_lt.1 h'⟩)
      · exact Or.inl ⟨hu, h⟩
    have h2 := ed_union_le_left (G := G) (A := TM)
      (B := TB G M {x₀} X K k ∪ TE G M {x₀} X K k ∪ TG) (C := B)
    have h3 := ed_union_le_left (G := G) (A := TB G M {x₀} X K k ∪ TE G M {x₀} X K k)
      (B := TG) (C := B)
    have h4 := ed_union_le_left (G := G) (A := TB G M {x₀} X K k) (B := TE G M {x₀} X K k) (C := B)
    have h5 := hreg.le_left (TB G M {x₀} X K k) B
    have h6 := hreg.le_left (TE G M {x₀} X K k) B
    omega
  have hTGB : ed G TG B ≤ ed G B Hh + ed G B TM + ed G B O := by
    have h1 : ed G TG B ≤ ed G B (Hh ∪ TM ∪ O) := by
      rw [ed_eq_sum]
      refine (Finset.sum_le_sum fun t ht => ?_).trans
        (sum_ed_le (Finset.univ.filter (· ∈ TG)) (fun t => family G M {x₀} X k t) ?_ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        exact H.dormant_edges hreg hadm hhalf ht.1 ht.2.1 ht.2.2
      · intro t ht u hu htu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht hu
        exact H.claim_4_14 ht.1 hu.1 htu
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        exact H.claim_4_12 ht.1
    have h2 := ed_union_le_right (G := G) (A := B) (B := Hh ∪ TM) (C := O)
    have h3 := ed_union_le_right (G := G) (A := B) (B := Hh) (C := TM)
    omega
  rw [ed_comm B Hh, ed_comm B TM] at hTGB
  -- The growth of `B`.
  set Δ : Set V := A ∩ B' with hΔ
  have hBB' : B ⊆ B' := H.bothSet_mono (Nat.le_succ k)
  have hinB' : ∀ v ∈ A, IsHead G M {x₀} X (k+1) v → v ∈ Δ := by
    intro v hv h
    refine ⟨hv, h, ?_⟩
    rcases hv with h' | h'
    · obtain rfl : v = x₀ := h'; exact absurd h hnr
    · exact H.isTail_mono (Nat.le_succ k) h'.1
  have hΔcard : B.ncard + Δ.ncard ≤ B'.ncard := by
    rw [← Set.ncard_union_eq (dAB.symm.mono_right Set.inter_subset_left)
      (Set.toFinite _) (Set.toFinite _)]
    exact Set.ncard_le_ncard (Set.union_subset hBB' Set.inter_subset_right) (Set.toFinite _)
  have hAA : ed G A A ≤ ed G Δ A + ed G A Δ := by
    unfold ed
    refine (Finset.card_le_card (fun e he => ?_)).trans (Finset.card_union_le _ _)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at he ⊢
    rcases H.lemma_4_5 he.1 he.2.1 he.2.2 with h | h
    · exact Or.inl ⟨hinB' _ he.1 h, he.2.1, he.2.2⟩
    · exact Or.inr ⟨he.1, hinB' _ he.2.1 h, he.2.2⟩
  rw [ed_comm A Δ] at hAA
  have hTMB : ed G TM B ≤ ed G Δ B := ed_mono fun u hu v hv huv => by
    refine ⟨hinB' u hu.1 ?_, hv⟩
    by_contra h
    exact hu.2 ⟨hu.1, ⟨v, hv, huv⟩, h⟩
  have hΔdeg : ed G Δ A + ed G Δ B ≤ d * Δ.ncard := by
    rw [← ed_union_right dAB]; exact hreg.le_left _ _
  have hΔd : d * B.ncard + d * Δ.ncard ≤ d * B'.ncard := by
    rw [← mul_add]; exact Nat.mul_le_mul_left d hΔcard
  -- The growth of `X`.
  have hout : ed G A O + ed G B O ≤ forbiddenEdges G (X k) (E k) + ed G (X k) (X (k+1) \ X k) := by
    rw [← ed_union_left dAB]
    unfold ed forbiddenEdges
    refine (Finset.card_le_card (fun e he => ?_)).trans (Finset.card_union_le _ _)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at he ⊢
    obtain ⟨h1, h2, h3⟩ := he
    have h1X : e.1 ∈ X k := by rw [hX]; exact h1.imp Or.inl id
    by_cases hE : e ∈ E k
    · exact Or.inl ⟨⟨h1X, h2, h3⟩, hE⟩
    · refine Or.inr ⟨h1X, ⟨?_, h2⟩, h3⟩
      obtain ⟨w, hw⟩ := hfree e.1 h1X e.2 h2 h3 hE
      have hw2 : w ∉ X k := fun h => h2 (H.partner h hw.symm)
      -- An even path to `e.1` in `X k`.
      have hpath : ∃ j ≤ k, AltReach G M 0 (X k) x₀ e.1 (2*j) := by
        have h4 : e.1 = x₀ ∨ IsTail G M {x₀} X k e.1 := by
          rcases h1 with (h | h) | h
          · exact Or.inl h
          · exact Or.inr h.1
          · exact Or.inr h.2
        rcases h4 with h | ⟨l, m1, m2, m3, s, hs, m4⟩
        · rw [h]
          exact ⟨0, by omega, fun _ => x₀, ⟨by intros; omega, by intros; omega⟩, rfl, rfl,
            fun _ _ => H.S_sub k rfl⟩
        · obtain rfl : s = x₀ := hs
          exact ⟨l/2, by omega, by rwa [show 2*(l/2) = l by omega]⟩
      obtain ⟨j, hj, hP⟩ := hpath
      have hnM : ¬ M.Adj e.1 e.2 := fun h => h2 (H.partner h1X h)
      have hP2 := (AltReach.edge (M := M) (c := 0 + 2*j) (A := {e.1, e.2}) h3
        (by simp only [hnM, false_iff]; omega) (by simp) (by simp)).glue
        (AltReach.edge (M := M) (c := 0 + 2*j + 1) (A := {e.2, w}) (H.matching.1 hw)
        (by simp only [hw, true_iff]; omega) (by simp) (by simp)) (by
          rintro v (rfl | rfl) (h | h)
          · exact h
          · exact absurd (h ▸ h1X) hw2
          · rfl
          · rfl)
      obtain ⟨p, hp, e0, e1, hpX⟩ := hP
      -- Its extension by `e.2` and the partner of `e.2`.
      let q : ℕ → V := fun i => if i ≤ 2*j then p i else if i = 2*j+1 then e.2 else w
      have q1 : ∀ i ≤ 2*j, q i = p i := fun i hi => by simp [q, hi]
      have q2 : q (2*j+1) = e.2 := by simp [q]
      have q3 : q (2*j+2) = w := by simp [q]
      rw [H.succ]
      refine Or.inr ⟨h2, w, hw2, hw, j, hj, q, ⟨?_, ?_⟩, ?_, ?_, ?_, Or.inl ⟨q2, q3⟩⟩
      · have key : ∀ a ≤ 2*j+2, ∀ b ≤ 2*j+2, a < b → q a ≠ q b := by
          intro a ha b hb hab h
          rcases Nat.lt_or_ge (2*j) b with hb' | hb'
          · rcases Nat.lt_or_ge (2*j) a with ha' | ha'
            · obtain rfl : a = 2*j+1 := by omega
              obtain rfl : b = 2*j+2 := by omega
              rw [q2, q3] at h; exact hw.ne h
            · rw [q1 a ha'] at h
              have h5 := hpX a ha'
              rcases (show b = 2*j+1 ∨ b = 2*j+2 by omega) with rfl | rfl
              · rw [h, q2] at h5; exact h2 h5
              · rw [h, q3] at h5; exact hw2 h5
          · rw [q1 a (by omega), q1 b hb'] at h
            have := hp.1 a (by omega) b hb' h; omega
        intro a ha b hb hab
        rcases lt_trichotomy a b with h | h | h
        · exact absurd hab (key a ha b hb h)
        · exact h
        · exact absurd hab.symm (key b hb a ha h)
      · intro a ha
        rcases Nat.lt_or_ge a (2*j) with h | h
        · rw [q1 a (by omega), q1 (a+1) (by omega)]; exact hp.2 a h
        · rcases (show a = 2*j ∨ a = 2*j+1 by omega) with rfl | rfl
          · rw [q1 _ le_rfl, q2, e1]
            exact ⟨h3, by simp only [hnM, false_iff]; omega⟩
          · rw [q2, q3]
            exact ⟨H.matching.1 hw, by simp only [hw, true_iff]; omega⟩
      · rw [q1 0 (by omega), e0]; rfl
      · intro i hi; rw [q1 i hi]; exact hpX i hi
      · rw [q1 _ le_rfl, q2, e1]; exact hE
  have hXcard : (X k).ncard + (X (k+1) \ X k).ncard = (X (k+1)).ncard := by
    rw [add_comm]; exact Set.ncard_sdiff_add_ncard_of_subset (H.mono_succ k) (Set.toFinite _)
  have hXd : d * (X k).ncard + d * (X (k+1) \ X k).ncard = d * (X (k+1)).ncard := by
    rw [← mul_add, hXcard]
  have hΔX := hreg.le_right (X k) (X (k+1) \ X k)
  have hbd : ed G (X k) O = ed G A O + ed G Hh O + ed G B O := by
    conv_lhs => rw [hX]
    rw [ed_union_left (Set.disjoint_union_left.2 ⟨dAB, dHB⟩), ed_union_left dAH]
  have hnf := allowed_add_forbidden (G := G) (X k) (E k)
  rw [← hO] at hnf
  omega

end Process
end CsokaLippner
