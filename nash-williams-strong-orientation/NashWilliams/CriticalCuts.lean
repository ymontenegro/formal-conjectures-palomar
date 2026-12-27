/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import NashWilliams.Basic

/-!
# Inequalities for cuts and pairs

Lemma 2 of Nash-Williams, with the case of equality used in Lemma 13B, and consequences of the
choice of a `Y`-minimal set.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

namespace NashWilliams
open Finset
variable {V E P : Type*} [Fintype V] [Fintype E] [Fintype P] [DecidableEq V]

theorem cut_submodular (G : Graph V E) (S T : Finset V) :
    (cut G (S ∩ T)).card + (cut G (S ∪ T)).card ≤ (cut G S).card + (cut G T).card := by
  classical
  have h : (∑ e : E, ((if ¬ (G.left e ∈ S ∩ T ↔ G.right e ∈ S ∩ T) then 1 else 0) +
      (if ¬ (G.left e ∈ S ∪ T ↔ G.right e ∈ S ∪ T) then 1 else 0))) ≤
      ∑ e : E, ((if ¬ (G.left e ∈ S ↔ G.right e ∈ S) then 1 else 0) +
        (if ¬ (G.left e ∈ T ↔ G.right e ∈ T) then 1 else (0 : ℕ))) := by
    apply sum_le_sum
    intro e _
    by_cases hlS : G.left e ∈ S <;> by_cases hrS : G.right e ∈ S <;>
      by_cases hlT : G.left e ∈ T <;> by_cases hrT : G.right e ∈ T <;>
      simp [hlS,hrS,hlT,hrT]
  simpa only [sum_add_distrib, ← cut_card_eq_sum] using h

theorem cut_posimodular (G : Graph V E) (S T : Finset V) :
    (cut G (S \ T)).card + (cut G (T \ S)).card ≤ (cut G S).card + (cut G T).card := by
  have h := cut_submodular G S Tᶜ
  have hi : S ∩ Tᶜ = S \ T := by ext; simp
  have hu : S ∪ Tᶜ = (T \ S)ᶜ := by ext; simp; tauto
  simpa only [hi,hu,cut_compl] using h

def reducedCut (G : Graph V E) (Q : Graph V P) (S : Finset V) : ℤ :=
  cutZ G S - cutZ Q S

theorem cutZ_eq_sum (G : Graph V E) (S : Finset V) :
    cutZ G S = ∑ e : E, if ¬ (G.left e ∈ S ↔ G.right e ∈ S) then 1 else 0 := by
  unfold cutZ
  rw [cut_card_eq_sum]
  push_cast
  rfl

/-- Lemma 2(ii), multiplied by two. It holds for any graph `Q` in the place of the pairs. -/
theorem reduced_cut_four_quadrants (G : Graph V E) (Q : Graph V P)
    (S T : Finset V) :
    reducedCut G Q (S ∩ T) + reducedCut G Q (S \ T) +
      reducedCut G Q (T \ S) + reducedCut G Q (Sᶜ ∩ Tᶜ) ≤
        2 * (reducedCut G Q S + cutZ G T) := by
  have hG : cutZ G (S ∩ T) + cutZ G (S \ T) +
      cutZ G (T \ S) + cutZ G (Sᶜ ∩ Tᶜ) ≤ 2 * (cutZ G S + cutZ G T) := by
    simp only [cutZ_eq_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply sum_le_sum
    intro e _
    by_cases a : G.left e ∈ S <;> by_cases b : G.right e ∈ S <;>
      by_cases c : G.left e ∈ T <;> by_cases d : G.right e ∈ T <;>
      simp [a,b,c,d]
  have hQ : 2 * cutZ Q S ≤ cutZ Q (S ∩ T) + cutZ Q (S \ T) +
      cutZ Q (T \ S) + cutZ Q (Sᶜ ∩ Tᶜ) := by
    simp only [cutZ_eq_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply sum_le_sum
    intro e _
    by_cases a : Q.left e ∈ S <;> by_cases b : Q.right e ∈ S <;>
      by_cases c : Q.left e ∈ T <;> by_cases d : Q.right e ∈ T <;>
      simp [a,b,c,d]
  unfold reducedCut
  omega

/-- The inequality of Lemma 2(iii). The case of equality is treated separately. -/
theorem reduced_cut_two_quadrants (G : Graph V E) (Q : Graph V P)
    (S T : Finset V) :
    reducedCut G Q (S \ T) + reducedCut G Q (T \ S) ≤
      reducedCut G Q S + cutZ G T + cutZ Q T := by
  have hG : cutZ G (S \ T) + cutZ G (T \ S) ≤ cutZ G S + cutZ G T := by
    unfold cutZ
    exact_mod_cast cut_posimodular G S T
  have hQ : cutZ Q S ≤ cutZ Q (S \ T) + cutZ Q (T \ S) + cutZ Q T := by
    simp only [cutZ_eq_sum, ← Finset.sum_add_distrib]
    apply sum_le_sum
    intro e _
    by_cases a : Q.left e ∈ S <;> by_cases b : Q.right e ∈ S <;>
      by_cases c : Q.left e ∈ T <;> by_cases d : Q.right e ∈ T <;>
      simp [a,b,c,d]
  unfold reducedCut
  omega

theorem reduced_cut_single_crossing (G : Graph V E) (Q : Graph V P)
    (S T : Finset V) (hQ : (cut Q T).card = 1) :
    reducedCut G Q (S \ T) + reducedCut G Q (T \ S) - 1 ≤
      reducedCut G Q S + cutZ G T := by
  have h := reduced_cut_two_quadrants G Q S T
  have : cutZ Q T = 1 := by simp [cutZ,hQ]
  omega

/-- The arithmetic of Case I of Lemma 13B, with the four demands at least `c - 1`, where the minimum
cut `c` is odd and the reduced degree `s` is even. -/
theorem odd_splice_case_I (s c q₁ q₂ q₃ q₄ : ℤ)
    (hs : Even s) (hc : Odd c)
    (h₁ : c - 1 ≤ q₁) (h₂ : c - 1 ≤ q₂)
    (h₃ : c - 1 ≤ q₃) (h₄ : c - 1 ≤ q₄)
    (hcut : q₁ + q₂ + q₃ + q₄ ≤ 2 * (s + c)) : c - 1 ≤ s := by
  obtain ⟨a,ha⟩ := hs
  obtain ⟨b,hb⟩ := hc
  omega

theorem odd_splice_case_I_local (s c k q₁ q₂ q₃ q₄ : ℤ)
    (hs : Even s) (hk : Even k) (hc : Odd c)
    (h₁ : k ≤ q₁) (h₂ : c - 1 ≤ q₂)
    (h₃ : k ≤ q₃) (h₄ : c - 1 ≤ q₄)
    (hcut : q₁ + q₂ + q₃ + q₄ ≤ 2 * (s + c)) : k ≤ s := by
  obtain ⟨a,ha⟩ := hs
  obtain ⟨b,hb⟩ := hc
  obtain ⟨d,hd⟩ := hk
  omega

def crossesZ (Q : Graph V P) (S : Finset V) (e : P) : ℤ :=
  if ¬ (Q.left e ∈ S ↔ Q.right e ∈ S) then 1 else 0

theorem single_crossing_equality_general (G : Graph V E) (Q : Graph V P)
    (S T : Finset V) (hQ : cutZ Q T = 1)
    (heq : reducedCut G Q (S \ T) + reducedCut G Q (T \ S) - 1 =
      reducedCut G Q S + cutZ G T)
    (e : P) (hcross : ¬ (Q.left e ∈ T ↔ Q.right e ∈ T)) :
    (Q.left e ∈ S ↔ Q.left e ∈ T) ∧ (Q.right e ∈ S ↔ Q.right e ∈ T) := by
  let f : P → ℤ := fun e => crossesZ Q (S \ T) e + crossesZ Q (T \ S) e +
    crossesZ Q T e - crossesZ Q S e
  have hf (a : P) : 0 ≤ f a := by
    dsimp [f,crossesZ]
    by_cases aS : Q.left a ∈ S <;> by_cases bS : Q.right a ∈ S <;>
      by_cases aT : Q.left a ∈ T <;> by_cases bT : Q.right a ∈ T <;>
      simp [aS,bS,aT,bT]
  have hsum : ∑ a : P, f a = cutZ Q (S \ T) + cutZ Q (T \ S) + cutZ Q T - cutZ Q S := by
    simp only [f, sum_sub_distrib, sum_add_distrib, cutZ_eq_sum, crossesZ]
  have hG : cutZ G (S \ T) + cutZ G (T \ S) ≤ cutZ G S + cutZ G T := by
    unfold cutZ
    exact_mod_cast cut_posimodular G S T
  have hsum_le : ∑ a : P, f a ≤ 0 := by
    rw [hsum]
    unfold reducedCut at heq
    omega
  have he : f e ≤ ∑ a : P, f a :=
    Finset.single_le_sum (fun a _ => hf a) (mem_univ e)
  have hfe : f e ≤ 0 := he.trans hsum_le
  dsimp [f,crossesZ] at hfe
  by_cases hlS : Q.left e ∈ S <;> by_cases hrS : Q.right e ∈ S <;>
    by_cases hlT : Q.left e ∈ T <;> by_cases hrT : Q.right e ∈ T <;> simp_all

theorem single_crossing_equality (G : Graph V E) (Q : Graph V P)
    (S T : Finset V) (hQ : cutZ Q T = 1)
    (heq : reducedCut G Q (S \ T) + reducedCut G Q (T \ S) - 1 =
      reducedCut G Q S + cutZ G T)
    (e : P) (hlT : Q.left e ∈ T) (hrT : Q.right e ∉ T) :
    Q.left e ∈ S ∧ Q.right e ∉ S := by
  have h := single_crossing_equality_general G Q S T hQ heq e (by tauto)
  exact ⟨h.1.mpr hlT, fun hs => hrT (h.2.mp hs)⟩

def between (G : Graph V E) (S T : Finset V) : Finset E :=
  univ.filter fun e => (G.left e ∈ S ∧ G.right e ∈ T) ∨
    (G.right e ∈ S ∧ G.left e ∈ T)

/-- The identity used to move `θ` in Case II of Lemma 13B. -/
theorem move_vertex_cut_identity (G : Graph V E) (S T : Finset V) (θ : V)
    (hθS : θ ∈ S) (hθT : θ ∈ T) :
    cutZ G (insert θ (T \ S)) + cutZ G (T.erase θ) =
      cutZ G (T \ S) + cutZ G T +
        2 * ((between G {θ} ((S ∩ T).erase θ)).card : ℤ) := by
  have hb : ((between G {θ} ((S ∩ T).erase θ)).card : ℤ) =
      ∑ e : E, if (G.left e = θ ∧ G.right e ∈ (S ∩ T).erase θ) ∨
        (G.right e = θ ∧ G.left e ∈ (S ∩ T).erase θ) then 1 else 0 := by
    simp only [between, mem_singleton]
    rw [← Finset.sum_boole]
  rw [hb]
  simp only [cutZ_eq_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply sum_congr rfl
  intro e _
  by_cases hl : G.left e = θ <;> by_cases hr : G.right e = θ <;>
    by_cases hlS : G.left e ∈ S <;> by_cases hrS : G.right e ∈ S <;>
    by_cases hlT : G.left e ∈ T <;> by_cases hrT : G.right e ∈ T <;>
    simp_all [eq_comm]

theorem move_vertex_does_not_increase_cut (G : Graph V E)
    (S T : Finset V) (θ : V) (hθS : θ ∈ S) (hθT : θ ∈ T)
    (hind : between G {θ} ((S ∩ T).erase θ) = ∅)
    (hmin : cutZ G T ≤ cutZ G (T.erase θ)) :
    cutZ G (insert θ (T \ S)) ≤ cutZ G (T \ S) := by
  have h := move_vertex_cut_identity G S T θ hθS hθT
  rw [hind] at h
  simp only [card_empty, Nat.cast_zero, mul_zero, add_zero] at h
  omega

theorem pairCut_insert (p : V → V) (hp : Function.Involutive p)
    (U : Finset V) (θ : V) (hθ : θ ∉ U) (hpθ : p θ ∉ U) (hne : p θ ≠ θ) :
    pairCut p (insert θ U) = pairCut p U + 1 := by
  have hback (v : V) (hv : v ∈ U) : p v ≠ θ := by
    intro hvp
    have h := hp v
    rw [hvp] at h
    exact hpθ (h.symm ▸ hv)
  have hf : U.filter (fun v => p v ∉ insert θ U) = U.filter (fun v => p v ∉ U) := by
    apply filter_congr
    intro v hv
    simp [hback v hv]
  unfold pairCut
  rw [filter_insert, hf]
  simp [hne,hpθ,hθ]

theorem move_vertex_reduces_pair_cut (G : Graph V E) (p : V → V)
    (hp : Function.Involutive p) (S T : Finset V) (θ : V)
    (hθS : θ ∈ S) (hθT : θ ∈ T) (hpθ : p θ ∉ T \ S) (hne : p θ ≠ θ)
    (hind : between G {θ} ((S ∩ T).erase θ) = ∅)
    (hmin : cutZ G T ≤ cutZ G (T.erase θ)) :
    pairReducedCut G p (insert θ (T \ S)) ≤ pairReducedCut G p (T \ S) - 1 := by
  have hcut := move_vertex_does_not_increase_cut G S T θ hθS hθT hind hmin
  have hpair := pairCut_insert p hp (T \ S) θ (by simp [hθS]) hpθ hne
  unfold pairReducedCut
  rw [hpair]
  push_cast
  omega

def demand (f : V → V → ℕ) (S : Finset V) : ℕ :=
  S.sup fun x => Sᶜ.sup fun y => f x y

theorem demand_le_iff (f : V → V → ℕ) (S : Finset V) (n : ℕ) :
    demand f S ≤ n ↔ ∀ x ∈ S, ∀ y ∉ S, f x y ≤ n := by
  simp [demand]

theorem le_demand (f : V → V → ℕ) {S : Finset V} {x y : V}
    (hx : x ∈ S) (hy : y ∉ S) : f x y ≤ demand f S := by
  exact le_sup_of_le hx (le_sup_of_le (mem_compl.mpr hy) le_rfl)

theorem demand_skew_supermodular (f : V → V → ℕ) (hf : ∀ x y, f x y = f y x)
    (S T : Finset V) :
    demand f S + demand f T ≤ demand f (S ∩ T) + demand f (S ∪ T) ∨
    demand f S + demand f T ≤ demand f (S \ T) + demand f (T \ S) := by
  classical
  by_cases hs : S.Nonempty
  · by_cases hsc : Sᶜ.Nonempty
    · by_cases ht : T.Nonempty
      · by_cases htc : Tᶜ.Nonempty
        · obtain ⟨a,ha,hea⟩ := Finset.exists_mem_eq_sup S hs (fun x => Sᶜ.sup fun y => f x y)
          obtain ⟨b,hb,heb⟩ := Finset.exists_mem_eq_sup Sᶜ hsc (f a)
          obtain ⟨c,hc,hec⟩ := Finset.exists_mem_eq_sup T ht (fun x => Tᶜ.sup fun y => f x y)
          obtain ⟨d,hd,hed⟩ := Finset.exists_mem_eq_sup Tᶜ htc (f c)
          have heS : demand f S = f a b := hea.trans heb
          have heT : demand f T = f c d := hec.trans hed
          have bound (x y : V) (U : Finset V)
              (h : (x ∈ U ∧ y ∉ U) ∨ (y ∈ U ∧ x ∉ U)) : f x y ≤ demand f U := by
            rcases h with h | h
            · exact le_demand f h.1 h.2
            · rw [hf x y]; exact le_demand f h.1 h.2
          have h1 := bound a b (S ∩ T)
          have h2 := bound a b (S ∪ T)
          have h3 := bound a b (S \ T)
          have h4 := bound a b (T \ S)
          have h5 := bound c d (S ∩ T)
          have h6 := bound c d (S ∪ T)
          have h7 := bound c d (S \ T)
          have h8 := bound c d (T \ S)
          rw [heS, heT]
          have hb' : b ∉ S := mem_compl.mp hb
          have hd' : d ∉ T := mem_compl.mp hd
          clear bound
          by_cases haT : a ∈ T <;> by_cases hbT : b ∈ T <;>
            by_cases hcS : c ∈ S <;> by_cases hdS : d ∈ S <;>
            simp_all only [mem_inter, mem_union, mem_sdiff, not_true_eq_false,
              not_false_eq_true, true_and, false_and, and_true, and_false,
              true_or, false_or, or_true, or_false, implies_true, true_implies] <;> omega
        · have htc' : Tᶜ = ∅ := not_nonempty_iff_eq_empty.mp htc
          have ht' : T = univ := by
            simpa only [compl_compl, compl_empty] using congrArg (fun A : Finset V => Aᶜ) htc'
          subst T
          simp [demand]
      · have ht' : T = ∅ := not_nonempty_iff_eq_empty.mp ht
        subst T
        simp [demand]
    · have hsc' : Sᶜ = ∅ := not_nonempty_iff_eq_empty.mp hsc
      have hs' : S = univ := by
        simpa only [compl_compl, compl_empty] using congrArg (fun A : Finset V => Aᶜ) hsc'
      subst S
      exact Or.inl (by simp [add_comm])
  · have hs' : S = ∅ := not_nonempty_iff_eq_empty.mp hs
    subst S
    simp [demand]

theorem rounded_demand_skew_supermodular (f : V → V → ℕ)
    (hf : ∀ x y, f x y = f y x) (S T : Finset V) :
    let r := demand (fun x y => 2 * (f x y / 2))
    r S + r T ≤ r (S ∩ T) + r (S ∪ T) ∨
      r S + r T ≤ r (S \ T) + r (T \ S) := by
  exact demand_skew_supermodular _ (by intro x y; rw [hf x y]) S T

theorem pairReducedCut_compl (G : Graph V E) {p : V → V}
    (hp : Function.Involutive p) (S : Finset V) :
    pairReducedCut G p Sᶜ = pairReducedCut G p S := by
  simp only [pairReducedCut, cutZ_compl, pairCut_compl hp]

theorem demand_compl (f : V → V → ℕ) (hf : ∀ x y, f x y = f y x)
    (S : Finset V) : demand f Sᶜ = demand f S := by
  apply le_antisymm
  · rw [demand_le_iff]
    intro x hx y hy
    rw [hf x y]
    exact le_demand f (by simpa using hy) (by simpa using hx)
  · rw [demand_le_iff]
    intro x hx y hy
    rw [hf x y]
    exact le_demand f (by simpa using hy) (by simpa using hx)

/-- Lemma 12(i): the cut of a `Y`-minimal set is at most the connectivity of any two vertices of
`Y`. -/
theorem YMinimal.le_localConnectivity {G : Graph V E} {Y T : Finset V}
    (hT : YMinimal G Y T) {x y : V} (hx : x ∈ Y) (hy : y ∈ Y) (hne : x ≠ y) :
    (cut G T).card ≤ localConnectivity G x y := by
  apply NashWilliams.le_localConnectivity G hne
  intro S hxS hyS
  have h := hT.2 S ⟨⟨x, mem_inter.mpr ⟨hx,hxS⟩⟩,
    ⟨y, mem_sdiff.mpr ⟨hy,hyS⟩⟩⟩
  unfold cutZ at h
  exact_mod_cast h

/-- The bound `c - 1` used in Lemma 13B follows from minimality and the parity of the cut. -/
theorem YMinimal.rounded_lower {G : Graph V E} {Y T : Finset V}
    (hT : YMinimal G Y T) (hodd : Odd (cut G T).card)
    {x y : V} (hx : x ∈ Y) (hy : y ∈ Y) (hne : x ≠ y) :
    cutZ G T - 1 ≤ (2 * (localConnectivity G x y / 2) : ℕ) := by
  have h := hT.le_localConnectivity hx hy hne
  obtain ⟨n,hn⟩ := hodd
  unfold cutZ
  omega

theorem feasible_reduced (G : Graph V E) (p : V → V) (S : Finset V)
    (h : Feasible G p S) {x y : V} (hx : x ∈ S) (hy : y ∉ S) :
    (2 * (localConnectivity G x y / 2) : ℕ) ≤ pairReducedCut G p S := by
  have := h x hx y hy
  unfold pairReducedCut cutZ
  omega

theorem feasible_demand_reduced (G : Graph V E) (p : V → V) (S : Finset V)
    (h : Feasible G p S) :
    (demand (fun x y => 2 * (localConnectivity G x y / 2)) S : ℤ) ≤
      pairReducedCut G p S := by
  by_cases hs : S.Nonempty
  · by_cases hsc : Sᶜ.Nonempty
    · obtain ⟨x,hx,he⟩ := exists_mem_eq_sup S hs
        (fun x => Sᶜ.sup fun y => 2 * (localConnectivity G x y / 2))
      obtain ⟨y,hy,he'⟩ := exists_mem_eq_sup Sᶜ hsc
        (fun y => 2 * (localConnectivity G x y / 2))
      have hd : demand (fun x y => 2 * (localConnectivity G x y / 2)) S =
          2 * (localConnectivity G x y / 2) := he.trans he'
      rw [hd]
      exact feasible_reduced G p S h hx (mem_compl.mp hy)
    · have hs' : S = univ := by
        simpa only [compl_compl, compl_empty] using
          congrArg (fun U : Finset V => Uᶜ) (not_nonempty_iff_eq_empty.mp hsc)
      subst S
      simp [demand,pairReducedCut,cutZ,cut,pairCut]
  · have hs' := not_nonempty_iff_eq_empty.mp hs
    subst S
    simp [demand,pairReducedCut,cutZ,cut,pairCut]

end NashWilliams
