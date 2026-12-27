/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import NashWilliams.Basic

/-!
# Deleting an edge, and minimal cuts of one vertex

Existence of some odd-vertex-pairing, Lemmas 9 and 10 on the deletion of an edge, and the main step
of Lemma 14, for a `Y`-minimal set with one vertex.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

@[expose] public section

namespace NashWilliams
open Finset
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-! ### Existence of an odd-vertex-pairing -/

theorem exists_involution_of_even (O : Finset V) (hO : Even O.card) :
    ∃ p : V → V, Function.Involutive p ∧ ∀ v, p v = v ↔ v ∉ O := by
  induction hn : O.card using Nat.strong_induction_on generalizing O with
  | _ n ih =>
    by_cases h0 : O = ∅
    · subst h0; exact ⟨id, fun _ => rfl, by simp⟩
    · obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr h0
      have h1 : (O.erase a).card + 1 = O.card := card_erase_add_one ha
      have h2 : (O.erase a).Nonempty := by
        rw [← card_pos]; obtain ⟨k, hk⟩ := hO; omega
      obtain ⟨b, hb⟩ := h2
      have h3 := card_erase_add_one hb
      obtain ⟨p, hp, hfix⟩ := ih ((O.erase a).erase b).card (by omega) _
        (by obtain ⟨k, hk⟩ := hO; exact ⟨k - 1, by omega⟩) rfl
      have hab : b ≠ a := (mem_erase.mp hb).1
      have hbO : b ∈ O := (mem_erase.mp hb).2
      have hpa : p a = a := (hfix a).mpr (by simp)
      have hpb : p b = b := (hfix b).mpr (by simp)
      have hcomm (v : V) : p (Equiv.swap a b v) = Equiv.swap a b (p v) := by
        by_cases hva : v = a
        · subst hva; simp [hpa, hpb]
        by_cases hvb : v = b
        · subst hvb; simp [hpa, hpb]
        have h4 : p v ≠ a := fun h => hva (by rw [← hp v, h, hpa])
        have h5 : p v ≠ b := fun h => hvb (by rw [← hp v, h, hpb])
        rw [Equiv.swap_apply_of_ne_of_ne hva hvb, Equiv.swap_apply_of_ne_of_ne h4 h5]
      refine ⟨fun v => Equiv.swap a b (p v), fun v => ?_, fun v => ?_⟩
      · simp [hcomm, hp v]
      · by_cases hva : v = a
        · subst hva; simp [hpa, hab, ha]
        by_cases hvb : v = b
        · subst hvb; simp [hpb, hab.symm, hbO]
        have h4 : p v ≠ a := fun h => hva (by rw [← hp v, h, hpa])
        have h5 : p v ≠ b := fun h => hvb (by rw [← hp v, h, hpb])
        simp only [Equiv.swap_apply_of_ne_of_ne h4 h5, hfix, mem_erase, hva, hvb, ne_eq,
          not_false_eq_true, true_and]

theorem exists_oddPairing (G : Graph V E) : ∃ p : V → V, IsOddPairing G p := by
  have h := cut_mod_two G univ
  have hc : cut G univ = ∅ := by simp [cut]
  rw [hc, card_empty] at h
  obtain ⟨p, hp, hfix⟩ := exists_involution_of_even
    (univ.filter fun v => ¬ Even (degree G v)) (Nat.even_iff.mpr (by omega))
  exact ⟨p, hp, fun v => by rw [hfix]; simp⟩

/-! ### Deleting an edge: Lemma 9 -/

section Delete
variable [DecidableEq E]

theorem deleteEdge_cut_card (G : Graph V E) (e : E) (S : Finset V) :
    (cut G S).card = (cut (G.deleteEdge e) S).card + if e ∈ cut G S then 1 else 0 := by
  have hmap : (cut (G.deleteEdge e) S).map (Function.Embedding.subtype (· ≠ e)) =
      (cut G S).erase e := by
    ext f
    constructor
    · intro h
      obtain ⟨a, ha, rfl⟩ := mem_map.mp h
      exact mem_erase.mpr ⟨a.property, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩⟩
    · intro h
      obtain ⟨hne, hf⟩ := mem_erase.mp h
      exact mem_map.mpr ⟨⟨f, hne⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2⟩, rfl⟩
  have h := congrArg card hmap
  rw [card_map] at h
  rw [h]
  split
  · next he => exact (card_erase_add_one he).symm
  · next he => rw [erase_eq_of_notMem he]; rfl

theorem deleteEdge_degree (G : Graph V E) (e : E) (v : V) :
    degree G v = degree (G.deleteEdge e) v +
      ((if G.left e = v then 1 else 0) + if G.right e = v then 1 else 0) := by
  rw [degree_eq_sum, degree_eq_sum]
  rw [← Fintype.sum_subtype_add_sum_subtype (· ≠ e)]
  congr 1
  have : ∀ x : {x : E // ¬ x ≠ e}, x.val = e := fun x => not_not.mp x.property
  have huniq : Unique {x : E // ¬ x ≠ e} :=
    ⟨⟨⟨e, by simp⟩⟩, fun x => Subtype.ext (this x)⟩
  rw [Fintype.sum_unique, this]

/-- Lemma 9: deleting an edge that is in no even minimum cut between `x` and `y` does not decrease
their rounded connectivity. -/
theorem rounded_local_deleteEdge (G : Graph V E) (e : E) {x y : V} (hxy : x ≠ y)
    (hsafe : ∀ S : Finset V, x ∈ S → y ∉ S → e ∈ cut G S →
      (cut G S).card = localConnectivity G x y → Odd (cut G S).card) :
    localConnectivity G x y / 2 ≤ localConnectivity (G.deleteEdge e) x y / 2 := by
  obtain ⟨S, hx, hy, hS⟩ := localConnectivity_attained (G.deleteEdge e) hxy
  have hle := localConnectivity_le_cut G S hx hy
  have hc := deleteEdge_cut_card G e S
  by_cases he : e ∈ cut G S
  · rw [if_pos he] at hc
    by_cases heq : (cut G S).card = localConnectivity G x y
    · obtain ⟨k, hk⟩ := hsafe S hx hy he heq
      omega
    · omega
  · rw [if_neg he] at hc
    omega

/-! ### Repairing the pairing: Lemma 10 -/

/-- Twice the number of separated pairs, as a sum over the vertices. -/
theorem two_mul_pairCut {p : V → V} (hp : Function.Involutive p) (S : Finset V) :
    2 * pairCut p S = ∑ v, if (v ∈ S ↔ p v ∈ S) then 0 else 1 := by
  have h1 : pairCut p S = ∑ v, if v ∈ S ∧ p v ∉ S then 1 else 0 := by
    unfold pairCut
    rw [← card_filter]
    congr 1
    ext v; simp
  have h2 : pairCut p Sᶜ = ∑ v, if v ∉ S ∧ p v ∈ S then 1 else 0 := by
    unfold pairCut
    rw [← card_filter]
    congr 1
    ext v; simp
  rw [pairCut_compl hp] at h2
  have h3 : 2 * pairCut p S = (∑ v, if v ∈ S ∧ p v ∉ S then 1 else 0) +
      ∑ v, if v ∉ S ∧ p v ∈ S then 1 else 0 := by omega
  rw [h3, ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  by_cases a : v ∈ S <;> by_cases b : p v ∈ S <;> simp [a, b]

/-- A comparison of the pairs separated by two involutions that agree outside `T`. -/
theorem pairCut_le_of_agree {p r : V → V} (hp : Function.Involutive p)
    (hr : Function.Involutive r) (S T : Finset V) (δ : ℕ) (hT : ∀ v ∉ T, r v = p v)
    (h : (∑ v ∈ T, if (v ∈ S ↔ r v ∈ S) then 0 else 1) ≤
      (∑ v ∈ T, if (v ∈ S ↔ p v ∈ S) then 0 else 1) + 2 * δ) :
    pairCut r S ≤ pairCut p S + δ := by
  have h1 := two_mul_pairCut hp S
  have h2 := two_mul_pairCut hr S
  rw [← sum_add_sum_compl T] at h1 h2
  have h3 : (∑ v ∈ Tᶜ, if (v ∈ S ↔ r v ∈ S) then 0 else 1) =
      ∑ v ∈ Tᶜ, if (v ∈ S ↔ p v ∈ S) then 0 else 1 :=
    sum_congr rfl fun v hv => by rw [hT v (mem_compl.mp hv)]
  omega

/-- The five cases of Lemma 10, with Lemma 10A. Adding the edge `ab` to the graph of the pairs
leaves disjoint paths, and each one is replaced by the pair of its ends. -/
theorem exists_repair {p : V → V} (hp : Function.Involutive p) {a b : V} (hab : a ≠ b) :
    ∃ r : V → V, Function.Involutive r ∧
      (∀ v, r v = v ↔ if v = a ∨ v = b then p v ≠ v else p v = v) ∧
      ∀ S : Finset V, pairCut r S ≤ pairCut p S + if (a ∈ S ↔ b ∈ S) then 0 else 1 := by
  by_cases ha : p a = a <;> by_cases hb : p b = b
  · -- (i) `a` and `b` are fixed: pair them
    have key (v : V) (h1 : v ≠ a) (h2 : v ≠ b) : p v ≠ a ∧ p v ≠ b :=
      ⟨fun h => h1 (by rw [← hp v, h, ha]), fun h => h2 (by rw [← hp v, h, hb])⟩
    let r : V → V := fun v => if v = a then b else if v = b then a else p v
    have hr : Function.Involutive r := by
      intro v
      by_cases h1 : v = a
      · subst h1; simp [r, hab.symm]
      by_cases h2 : v = b
      · subst h2; simp [r, hab]
      simp [r, h1, h2, key v h1 h2, hp v]
    refine ⟨r, hr, ?_, fun S => ?_⟩
    · intro v
      by_cases h1 : v = a
      · subst h1; simp [r, ha, hab.symm]
      by_cases h2 : v = b
      · subst h2; simp [r, hb, hab, hab.symm]
      simp [r, h1, h2]
    · apply pairCut_le_of_agree hp hr S {a, b}
      · intro v hv
        simp only [mem_insert, mem_singleton, not_or] at hv
        simp [r, hv]
      · rw [sum_pair hab, sum_pair hab]
        by_cases A : a ∈ S <;> by_cases B : b ∈ S <;> simp [r, hab.symm, ha, hb, A, B]
  · -- (ii) `a` is fixed and `b` is paired with `c`: pair `a` and `c`
    obtain ⟨c, hc⟩ : ∃ c, p b = c := ⟨_, rfl⟩
    have hcb : c ≠ b := fun h => hb (hc.trans h)
    have hpc : p c = b := by rw [← hc, hp b]
    have hca : c ≠ a := by rintro rfl; exact hab (ha.symm.trans hpc)
    have key (v : V) (h1 : v ≠ a) (h2 : v ≠ b) (h3 : v ≠ c) : p v ≠ a ∧ p v ≠ b ∧ p v ≠ c :=
      ⟨fun h => h1 (by rw [← hp v, h, ha]), fun h => h3 (by rw [← hp v, h, hc]),
        fun h => h2 (by rw [← hp v, h, hpc])⟩
    let r : V → V := fun v => if v = a then c else if v = c then a else if v = b then b else p v
    have hr : Function.Involutive r := by
      intro v
      by_cases h1 : v = a
      · subst h1; simp [r, hca]
      by_cases h3 : v = c
      · subst h3; simp [r, hca]
      by_cases h2 : v = b
      · subst h2; simp [r, hab.symm, hcb.symm]
      simp [r, h1, h2, h3, key v h1 h2 h3, hp v]
    refine ⟨r, hr, ?_, fun S => ?_⟩
    · intro v
      by_cases h1 : v = a
      · subst h1; simp [r, ha, hca]
      by_cases h3 : v = c
      · subst h3; simp [r, hca, hca.symm, hcb, hpc, hcb.symm]
      by_cases h2 : v = b
      · subst h2; simp [r, hab.symm, hcb.symm, hc, hcb]
      simp [r, h1, h2, h3]
    · apply pairCut_le_of_agree hp hr S {a, b, c}
      · intro v hv
        simp only [mem_insert, mem_singleton, not_or] at hv
        simp [r, hv]
      · have n1 : a ∉ ({b, c} : Finset V) := by simp [hab, hca.symm]
        rw [sum_insert n1, sum_pair hcb.symm, sum_insert n1, sum_pair hcb.symm]
        by_cases A : a ∈ S <;> by_cases B : b ∈ S <;> by_cases C : c ∈ S <;>
          simp [r, hab.symm, hca, hcb, hcb.symm, ha, hc, hpc, A, B, C]
  · -- (iii) `b` is fixed and `a` is paired with `c`: pair `b` and `c`
    obtain ⟨c, hc⟩ : ∃ c, p a = c := ⟨_, rfl⟩
    have hca : c ≠ a := fun h => ha (hc.trans h)
    have hpc : p c = a := by rw [← hc, hp a]
    have hcb : c ≠ b := by rintro rfl; exact hab (hpc.symm.trans hb)
    have key (v : V) (h1 : v ≠ a) (h2 : v ≠ b) (h3 : v ≠ c) : p v ≠ a ∧ p v ≠ b ∧ p v ≠ c :=
      ⟨fun h => h3 (by rw [← hp v, h, hc]), fun h => h2 (by rw [← hp v, h, hb]),
        fun h => h1 (by rw [← hp v, h, hpc])⟩
    let r : V → V := fun v => if v = b then c else if v = c then b else if v = a then a else p v
    have hr : Function.Involutive r := by
      intro v
      by_cases h1 : v = b
      · subst h1; simp [r, hcb]
      by_cases h3 : v = c
      · subst h3; simp [r, hcb]
      by_cases h2 : v = a
      · subst h2; simp [r, hab, hca.symm]
      simp [r, h1, h2, h3, key v h2 h1 h3, hp v]
    refine ⟨r, hr, ?_, fun S => ?_⟩
    · intro v
      by_cases h1 : v = b
      · subst h1; simp [r, hb, hcb]
      by_cases h3 : v = c
      · subst h3; simp [r, hca, hca.symm, hcb, hpc, hcb.symm]
      by_cases h2 : v = a
      · subst h2; simp [r, hab, hca.symm, hc, hca]
      simp [r, h1, h2, h3]
    · apply pairCut_le_of_agree hp hr S {a, b, c}
      · intro v hv
        simp only [mem_insert, mem_singleton, not_or] at hv
        simp [r, hv]
      · have n1 : a ∉ ({b, c} : Finset V) := by simp [hab, hca.symm]
        rw [sum_insert n1, sum_pair hcb.symm, sum_insert n1, sum_pair hcb.symm]
        by_cases A : a ∈ S <;> by_cases B : b ∈ S <;> by_cases C : c ∈ S <;>
          simp [r, hab, hab.symm, hca, hca.symm, hcb, hcb.symm, hb, hc, hpc, A, B, C]
  · by_cases hpab : p a = b
    · -- (iv) `a` is paired with `b`: fix both
      have hpba : p b = a := by rw [← hpab, hp a]
      have key (v : V) (h1 : v ≠ a) (h2 : v ≠ b) : p v ≠ a ∧ p v ≠ b :=
        ⟨fun h => h2 (by rw [← hp v, h, hpab]), fun h => h1 (by rw [← hp v, h, hpba])⟩
      let r : V → V := fun v => if v = a then a else if v = b then b else p v
      have hr : Function.Involutive r := by
        intro v
        by_cases h1 : v = a
        · subst h1; simp [r]
        by_cases h2 : v = b
        · subst h2; simp [r, hab.symm]
        simp [r, h1, h2, key v h1 h2, hp v]
      refine ⟨r, hr, ?_, fun S => ?_⟩
      · intro v
        by_cases h1 : v = a
        · subst h1; simp [r, ha]
        by_cases h2 : v = b
        · subst h2; simp [r, hb, hab.symm]
        simp [r, h1, h2]
      · apply pairCut_le_of_agree hp hr S {a, b}
        · intro v hv
          simp only [mem_insert, mem_singleton, not_or] at hv
          simp [r, hv]
        · rw [sum_pair hab, sum_pair hab]
          simp [r, hab.symm]
    · -- (v) `a` is paired with `c` and `b` with `d`: pair `c` and `d`
      obtain ⟨c, hc⟩ : ∃ c, p a = c := ⟨_, rfl⟩
      obtain ⟨d, hd⟩ : ∃ d, p b = d := ⟨_, rfl⟩
      have hca : c ≠ a := fun h => ha (hc.trans h)
      have hcb : c ≠ b := fun h => hpab (hc.trans h)
      have hdb : d ≠ b := fun h => hb (hd.trans h)
      have hpc : p c = a := by rw [← hc, hp a]
      have hpd : p d = b := by rw [← hd, hp b]
      have hda : d ≠ a := by rintro rfl; exact hpab hpd
      have hcd : c ≠ d := by rintro rfl; exact hab (hpc.symm.trans hpd)
      have key (v : V) (h1 : v ≠ a) (h2 : v ≠ b) (h3 : v ≠ c) (h4 : v ≠ d) :
          p v ≠ a ∧ p v ≠ b ∧ p v ≠ c ∧ p v ≠ d :=
        ⟨fun h => h3 (by rw [← hp v, h, hc]), fun h => h4 (by rw [← hp v, h, hd]),
          fun h => h1 (by rw [← hp v, h, hpc]), fun h => h2 (by rw [← hp v, h, hpd])⟩
      let r : V → V := fun v =>
        if v = c then d else if v = d then c else if v = a then a else if v = b then b else p v
      have hr : Function.Involutive r := by
        intro v
        by_cases h3 : v = c
        · subst h3; simp [r, hcd.symm]
        by_cases h4 : v = d
        · subst h4; simp [r]
        by_cases h1 : v = a
        · subst h1; simp [r, hca.symm, hda.symm]
        by_cases h2 : v = b
        · subst h2; simp [r, hcb.symm, hdb.symm, hab.symm]
        simp [r, h1, h2, h3, h4, key v h1 h2 h3 h4, hp v]
      refine ⟨r, hr, ?_, fun S => ?_⟩
      · intro v
        by_cases h3 : v = c
        · subst h3; simp [r, hcd.symm, hca, hcb, hpc, hca.symm]
        by_cases h4 : v = d
        · subst h4; simp [r, hcd, hcd.symm, hda, hdb, hpd, hdb.symm]
        by_cases h1 : v = a
        · subst h1; simp [r, hca.symm, hda.symm, ha]
        by_cases h2 : v = b
        · subst h2; simp [r, hcb.symm, hdb.symm, hab.symm, hb]
        simp [r, h1, h2, h3, h4]
      · apply pairCut_le_of_agree hp hr S {a, b, c, d}
        · intro v hv
          simp only [mem_insert, mem_singleton, not_or] at hv
          simp [r, hv]
        · have n1 : a ∉ ({b, c, d} : Finset V) := by simp [hab, hca.symm, hda.symm]
          have n2 : b ∉ ({c, d} : Finset V) := by simp [hcb.symm, hdb.symm]
          rw [sum_insert n1, sum_insert n2, sum_pair hcd,
            sum_insert n1, sum_insert n2, sum_pair hcd]
          by_cases A : a ∈ S <;> by_cases B : b ∈ S <;> by_cases C : c ∈ S <;>
            by_cases D : d ∈ S <;>
            simp [r, hab.symm, hca.symm, hda.symm, hcb.symm, hdb.symm, hcd.symm,
              hc, hd, hpc, hpd, A, B, C, D]

/-- Lemma 10: if an edge is in no even minimum cut between vertices of `Y`, an optimal pairing of
the graph without that edge gives a `Y`-optimal pairing. -/
theorem YOptimal_of_deleteEdge (G : Graph V E) (Y : Finset V) (e : E)
    (hne : G.left e ≠ G.right e)
    (hsafe : ∀ S : Finset V, ∀ x ∈ S, x ∈ Y → ∀ y ∉ S, y ∈ Y → e ∈ cut G S →
      (cut G S).card = localConnectivity G x y → Odd (cut G S).card)
    {P : V → V} (hP : IsOptimalPairing (G.deleteEdge e) P) :
    ∃ R, IsYOptimalPairing G Y R := by
  obtain ⟨R, hR, hfix, hcut⟩ := exists_repair hP.1.1 hne
  refine ⟨R, ⟨hR, fun v => ?_⟩, ?_⟩
  · rw [hfix]
    have hd := deleteEdge_degree G e v
    have hPv := hP.1.2 v
    by_cases h1 : v = G.left e
    · subst h1
      simp only [true_or, if_true, ne_eq, if_neg hne.symm] at hd ⊢
      rw [hPv, hd]; simp [Nat.even_add_one]
    · by_cases h2 : v = G.right e
      · subst h2
        simp only [or_true, if_true, ne_eq, if_neg hne] at hd ⊢
        rw [hPv, hd]; simp [Nat.even_add_one]
      · simp only [h1, h2, or_self, if_false, Ne.symm h1, Ne.symm h2, add_zero] at hd ⊢
        rw [hPv, hd]
  · intro S x hx hxY y hy hyY
    have hxy : x ≠ y := by rintro rfl; exact hy hx
    have h1 := rounded_local_deleteEdge G e hxy fun T hxT hyT he hc =>
      hsafe T x hxT hxY y hyT hyY he hc
    have h2 := hP.2 S x hx y hy
    have h3 := hcut S
    have h4 := deleteEdge_cut_card G e S
    have h5 : (if e ∈ cut G S then 1 else 0) =
        if (G.left e ∈ S ↔ G.right e ∈ S) then 0 else 1 := by
      by_cases h : (G.left e ∈ S ↔ G.right e ∈ S) <;> simp [cut, h]
    omega

end Delete

/-! ### Lemma 14: a `Y`-minimal set with one vertex -/

/-- The number of edges between `v` and `T`, for `v ∉ T`. -/
def star (G : Graph V E) (v : V) (T : Finset V) : ℕ :=
  ∑ e : E, ((if G.left e = v ∧ G.right e ∈ T then 1 else 0) +
    if G.right e = v ∧ G.left e ∈ T then 1 else 0)

/-- Lemma 14A, with `d(ω)` in the place of the connectivity. -/
theorem singleton_cut_bound (G : Graph V E) (Y : Finset V) (ω : V)
    (hω : YMinimal G Y {ω}) (hind : ∀ e, G.left e ∉ Y → G.right e ∉ Y → G.left e = G.right e)
    {p : V → V} (hp : IsOddPairing G p) (S : Finset V) (hS : S ∩ Y = {ω}) :
    2 * ((cut G {ω}).card / 2) + pairCut p S ≤ (cut G S).card := by
  have hωS : ω ∈ S := (mem_inter.mp (hS ▸ mem_singleton_self ω)).1
  have hωY : ω ∈ Y := (mem_inter.mp (hS ▸ mem_singleton_self ω)).2
  have hout (v : V) (hv : v ∈ S.erase ω) : v ∉ Y := fun h =>
    (mem_erase.mp hv).1 (mem_singleton.mp (hS ▸ mem_inter.mpr ⟨(mem_erase.mp hv).2, h⟩))
  have hsumv (a : V) (P : Prop) [Decidable P] :
      ∑ v ∈ S.erase ω, (if a = v ∧ P then 1 else 0) =
        if a ∈ S.erase ω ∧ P then 1 else (0 : ℕ) := by
    by_cases hP : P <;> simp [hP]
  -- `d(S) - d(ω) = ∑ (|A_τ| - |B_τ|)`, over the vertices `τ ≠ ω` of `S`
  have hA : (cut G S).card + ∑ v ∈ S.erase ω, star G v {ω} =
      (cut G {ω}).card + ∑ v ∈ S.erase ω, star G v Sᶜ := by
    unfold star
    rw [sum_comm, sum_comm (s := S.erase ω), cut_card_eq_sum, cut_card_eq_sum,
      ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    rw [sum_add_distrib, sum_add_distrib, hsumv, hsumv, hsumv, hsumv]
    by_cases hl : G.left e = ω <;> by_cases hr : G.right e = ω <;>
      by_cases hl' : G.left e ∈ S <;> by_cases hr' : G.right e ∈ S <;>
      simp_all
  -- `|B_τ| + 1 ≤ |A_τ|` if `τ` is odd, and `|B_τ| ≤ |A_τ|` in any case
  have hB (v : V) (hv : v ∈ S.erase ω) :
      star G v {ω} + (if p v = v then 0 else 1) ≤ star G v Sᶜ := by
    have hvω := (mem_erase.mp hv).1
    have hvS := (mem_erase.mp hv).2
    have h1 : (cut G {ω, v}).card + star G v {ω} = (cut G {ω}).card + star G v Sᶜ := by
      unfold star
      rw [cut_card_eq_sum, cut_card_eq_sum, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro e _
      have hin (a : V) (ha : a ∈ S) (haω : a ≠ ω) : a ∉ Y := hout a (mem_erase.mpr ⟨haω, ha⟩)
      have hi := hind e
      by_cases hl : G.left e = v
      · by_cases hr : G.right e = v
        · simp [hl, hr, hvω, hvS]
        · by_cases hr2 : G.right e = ω
          · simp [hl, hr2, hvω, Ne.symm hvω, hωS]
          · have hr3 : G.right e ∉ S := fun h =>
              hr ((hi (hl ▸ hin v hvS hvω) (hin _ h hr2)).symm.trans hl)
            simp [hl, hr, hr2, hr3, hvω]
      · by_cases hr : G.right e = v
        · by_cases hl2 : G.left e = ω
          · simp [hr, hl2, hvω, Ne.symm hvω, hωS]
          · have hl3 : G.left e ∉ S := fun h =>
              hl ((hi (hin _ h hl2) (hr ▸ hin v hvS hvω)).trans hr)
            simp [hr, hl, hl2, hl3, hvω]
        · simp [hl, hr]
    have h2 : (cut G {ω}).card ≤ (cut G {ω, v}).card := by
      have := hω.2 {ω, v} (by
        obtain ⟨-, y, hy⟩ := hω.1
        simp only [mem_sdiff, mem_singleton] at hy
        refine ⟨⟨ω, by simp [hωY]⟩, y, ?_⟩
        simp only [mem_sdiff, mem_insert, mem_singleton, not_or]
        exact ⟨hy.1, hy.2, fun h => hout v hv (h ▸ hy.1)⟩)
      unfold cutZ at this
      exact_mod_cast this
    have h3 : degree G v = star G v Sᶜ + star G v {ω} +
        2 * ∑ e : E, if G.left e = v ∧ G.right e = v then 1 else 0 := by
      unfold star
      rw [degree_eq_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro e _
      have hin (a : V) (ha : a ∈ S) (haω : a ≠ ω) : a ∉ Y := hout a (mem_erase.mpr ⟨haω, ha⟩)
      have hi := hind e
      by_cases hl : G.left e = v
      · by_cases hr : G.right e = v
        · simp [hl, hr, hvω, hvS]
        · by_cases hr2 : G.right e = ω
          · simp [hl, hr2, hvω, Ne.symm hvω, hωS]
          · have hr3 : G.right e ∉ S := fun h =>
              hr ((hi (hl ▸ hin v hvS hvω) (hin _ h hr2)).symm.trans hl)
            simp [hl, hr, hr2, hr3, hvω]
      · by_cases hr : G.right e = v
        · by_cases hl2 : G.left e = ω
          · simp [hr, hl2, hvω, Ne.symm hvω, hωS]
          · have hl3 : G.left e ∉ S := fun h =>
              hl ((hi (hin _ h hl2) (hr ▸ hin v hvS hvω)).trans hr)
            simp [hr, hl, hl2, hl3, hvω]
        · simp [hl, hr]
    have h4 := hp.2 v
    rw [Nat.even_iff] at h4
    split
    · omega
    · next h => rw [h4] at h; omega
  have hC := sum_le_sum hB
  rw [sum_add_distrib] at hC
  -- the separated pairs are counted at `ω` and at the odd vertices of `S` other than `ω`
  have hD : pairCut p S ≤ (if p ω = ω then 0 else 1) +
      ∑ v ∈ S.erase ω, if p v = v then 0 else 1 := by
    rw [add_sum_erase _ (fun v => if p v = v then 0 else 1) hωS]
    unfold pairCut
    rw [card_filter]
    apply sum_le_sum
    intro v hv
    by_cases h : p v = v
    · simp [h, hv]
    · simp only [if_neg h]; split <;> simp
  have hE : (cut G {ω}).card % 2 = degree G ω % 2 := by
    have := degree_sum_cut G {ω}
    rw [sum_singleton] at this
    omega
  have hF := hp.2 ω
  rw [Nat.even_iff] at hF
  by_cases h : p ω = ω
  · rw [if_pos h] at hD; omega
  · rw [if_neg h] at hD; rw [hF] at h; omega

/-- Lemma 14 when `{ω}` is `Y`-minimal: a pairing that is optimal for `Y \ {ω}` is optimal for `Y`.
-/
theorem YOptimal_of_singleton (G : Graph V E) (Y : Finset V) (ω : V)
    (hω : YMinimal G Y {ω}) (hind : ∀ e, G.left e ∉ Y → G.right e ∉ Y → G.left e = G.right e)
    {p : V → V} (hp : IsYOptimalPairing G (Y.erase ω) p) : IsYOptimalPairing G Y p := by
  have hωY : ω ∈ Y := by
    obtain ⟨⟨x, hx⟩, -⟩ := hω.1
    simp only [mem_inter, mem_singleton] at hx
    exact hx.2 ▸ hx.1
  -- sets that contain `ω` and not `θ`
  have main (S : Finset V) (hωS : ω ∈ S) (θ : V) (hθS : θ ∉ S) (hθY : θ ∈ Y) :
      2 * (localConnectivity G ω θ / 2) + pairCut p S ≤ (cut G S).card := by
    have hθω : θ ≠ ω := by rintro rfl; exact hθS hωS
    have hle : localConnectivity G ω θ ≤ (cut G {ω}).card :=
      localConnectivity_le_cut G _ (by simp) (by simpa using hθω)
    by_cases h : ∃ ψ ∈ S, ψ ∈ Y ∧ ψ ≠ ω
    · obtain ⟨ψ, hψS, hψY, hψω⟩ := h
      have h1 := hp.2 S ψ hψS (mem_erase.mpr ⟨hψω, hψY⟩) θ hθS (mem_erase.mpr ⟨hθω, hθY⟩)
      have h2 : (cut G {ω}).card ≤ localConnectivity G ψ θ := by
        apply le_localConnectivity G (by rintro rfl; exact hθS hψS)
        intro U hU hU'
        have := hω.2 U ⟨⟨ψ, mem_inter.mpr ⟨hψY, hU⟩⟩, θ, mem_sdiff.mpr ⟨hθY, hU'⟩⟩
        unfold cutZ at this
        exact_mod_cast this
      omega
    · have hS : S ∩ Y = {ω} := by
        ext v
        simp only [mem_inter, mem_singleton]
        constructor
        · rintro ⟨a, b⟩; by_contra hv; exact h ⟨v, a, b, hv⟩
        · rintro rfl; exact ⟨hωS, hωY⟩
      have := singleton_cut_bound G Y ω hω hind hp.1 S hS
      omega
  refine ⟨hp.1, fun S x hx hxY y hy hyY => ?_⟩
  by_cases hxω : x = ω
  · subst hxω; exact main S hx y hy hyY
  by_cases hyω : y = ω
  · subst hyω
    have := main Sᶜ (by simpa using hy) x (by simpa using hx) hxY
    rwa [cut_compl, pairCut_compl hp.1.1, localConnectivity_symm] at this
  · exact hp.2 S x hx (mem_erase.mpr ⟨hxω, hxY⟩) y hy (mem_erase.mpr ⟨hyω, hyY⟩)

end NashWilliams
