/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import KonigCases.CliqueTree
public import KonigCases.Subtrees

/-!
# Chordal graphs in which every vertex lies in finitely many maximal cliques

A root is chosen in each component, the order becomes well-founded, and the theorem on subtrees
gives the independent set and the partition into cliques.
-/

@[expose] public section

universe u

namespace KonigSpecialCases

variable {V : Type u} {G : SimpleGraph V}

theorem chordal_partition (hG : IsChordal G) (h : ∀ v, (maxCliques G v).Finite) :
    ∃ (I : Set V) (𝒞 : Set (Set V)), G.IsIndepSet I ∧ (∀ K ∈ 𝒞, G.IsClique K) ∧
      (∅ ∉ 𝒞 ∧ ∀ v : V, ∃! K, K ∈ 𝒞 ∧ v ∈ K) ∧ ∀ K ∈ 𝒞, ∃! a, a ∈ K ∧ a ∈ I := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨∅, ∅, by simp, by simp, ⟨by simp, fun x => isEmptyElim x⟩, by simp⟩
  obtain ⟨r, hr, hrb⟩ := cliqueTree hG h
  -- components: cliques linked by common vertices
  let lk : Set V → Set V → Prop := fun K L => ∃ v, K ∈ maxCliques G v ∧ L ∈ maxCliques G v
  let S : Setoid (Set V) := Relation.EqvGen.setoid lk
  let ρ : Set V → Set V := fun x => (Quotient.mk S x).out
  have hρS : ∀ x, S (ρ x) x := fun x => Quotient.mk_out x
  have hρe : ∀ x y, S x y → ρ x = ρ y := fun x y q => by
    show (Quotient.mk S x).out = (Quotient.mk S y).out
    rw [Quotient.sound q]
  have hρ2 : ∀ x, ρ (ρ x) = ρ x := fun x => hρe _ _ (hρS x)
  have hlk : ∀ v, ∀ x ∈ maxCliques G v, ∀ y ∈ maxCliques G v, S x y := fun v x hx y hy =>
    Relation.EqvGen.rel _ _ ⟨v, hx, hy⟩
  let r' : Set V → Set V → Prop := fun x y => r x y ∧ S x y
  have hr' : IsTreeOrder r' := by
    refine ⟨fun x => ⟨hr.1 x, S.refl x⟩, fun x y z a b => ⟨hr.2.1 _ _ _ a.1 b.1, S.trans a.2 b.2⟩,
      fun x y a b => hr.2.2.1 _ _ a.1 b.1, fun x y z a b => ?_⟩
    have e : S x y := S.trans a.2 (S.symm b.2)
    exact (hr.2.2.2 _ _ _ a.1 b.1).imp (fun q => ⟨q, e⟩) fun q => ⟨q, S.symm e⟩
  have hrb' : ∀ v, IsSubtree r' (maxCliques G v) := by
    intro v
    obtain ⟨t, ht, htz⟩ := hrb v
    exact ⟨t, ht, fun z hz => ⟨⟨(htz z hz).1, hlk v t ht z hz⟩, fun x a b =>
        (htz z hz).2 x a.1 b.1⟩⟩
  have hρr : ∀ x y, r' x y → ρ x = ρ y := fun x y q => hρe x y q.2
  let R := Reroot r' ρ
  have hR : IsTreeOrder R := reroot_treeOrder hr' hρr hρ2
  have hRb : ∀ v, IsSubtree R (maxCliques G v) := fun v => reroot_subtree hr' hρr hρ2 (h v) (hrb' v)
  -- finitely many elements lie below any given one
  have hstep : ∀ x y, lk x y → {u | R u x}.Finite → {u | R u y}.Finite := by
    rintro x y ⟨v, hx, hy⟩ hfin
    obtain ⟨t, ht, htz⟩ := hRb v
    refine (hfin.union (h v)).subset fun u hu => ?_
    rcases hR.2.2.2 u t y hu (htz y hy).1 with q | q
    · exact Or.inl (hR.2.1 _ _ _ q (htz x hx).1)
    · exact Or.inr ((htz y hy).2 u q hu)
  have hiff : ∀ x y, Relation.EqvGen lk x y → ({u | R u x}.Finite ↔ {u | R u y}.Finite) := by
    intro x y q
    induction q with
    | rel x y q => exact ⟨hstep x y q, hstep y x (q.imp fun v w => ⟨w.2, w.1⟩)⟩
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  have hIic : ∀ x, {u | R u x}.Finite := by
    intro x
    refine (hiff _ _ (hρS x)).1 ((Set.finite_singleton (ρ x)).subset fun u hu => ?_)
    have e : ρ u = ρ x := (reroot_const hρr hρ2 hu).trans (hρ2 x)
    exact hR.2.2.1 _ _ hu (e ▸ reroot_root hr' u)
  let ord : PartialOrder (Set V) :=
    { le := R, lt := fun x y => R x y ∧ ¬ R y x, lt_iff_le_not_ge := fun _ _ => Iff.rfl,
        le_refl := hR.1, le_trans := hR.2.1, le_antisymm := hR.2.2.1 }
  have hwf : WellFounded (ord.lt) := by
    refine Subrelation.wf (r := InvImage (· < ·) fun x => {u | R u x}.ncard) ?_
      (InvImage.wf _ Nat.lt_wfRel.wf)
    intro x y (hxy : R x y ∧ ¬ R y x)
    refine Set.ncard_lt_ncard ⟨fun u hu => hR.2.1 _ _ _ hu hxy.1, fun q => hxy.2 (q (hR.1 y))⟩
      (hIic y)
  choose top htop hall using hRb
  obtain ⟨A, hA1, hA2⟩ := @subtrees V (Set V) ord hwf hR.2.2.2 (maxCliques G) h top htop
    (fun v z hz => (hall v z hz).1) (fun v z hz => (hall v z hz).2)
  choose! m hm1 hm2 using hA2
  choose c hcA hc using hA1
  have hmem : ∀ K ∈ A, K ∈ maxCliques G (m K) := fun K hK => by
    have := htop (m K)
    rwa [hm1 K hK] at this
  have hcm : ∀ K ∈ A, c (m K) = K := fun K hK => hm2 K hK _ (hc _) (hcA _)
  -- two different marks share no maximal clique, since their tops would be comparable
  have hdis : ∀ K ∈ A, ∀ L ∈ A, ∀ z, z ∈ maxCliques G (m K) → z ∈ maxCliques G (m L) → K = L := by
    intro K hK L hL z hz1 hz2
    have h1 := (hall _ z hz1).1
    have h2 := (hall _ z hz2).1
    rw [hm1 K hK] at h1
    rw [hm1 L hL] at h2
    rcases hR.2.2.2 K L z h1 h2 with q | q
    · exact (hm2 K hK L ((hall _ z hz1).2 L (by rw [hm1 K hK]; exact q) h2) hL).symm
    · exact hm2 L hL K ((hall _ z hz2).2 K (by rw [hm1 L hL]; exact q) h1) hK
  refine ⟨{v | ∃ K ∈ A, v = m K}, {C | ∃ K ∈ A, C = {v | c v = K}}, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨K, hK, rfl⟩ _ ⟨L, hL, rfl⟩ hne hadj
    obtain ⟨z, hz, hsub⟩ := exists_maxClique (G := G) (S := {m K, m L}) (by
      rintro a (rfl | rfl) b (rfl | rfl) hab
      · exact absurd rfl hab
      · exact hadj
      · exact hadj.symm
      · exact absurd rfl hab)
    exact hne (by rw [hdis K hK L hL z ⟨hz, hsub (by simp)⟩ ⟨hz, hsub (by simp)⟩])
  · rintro C ⟨K, hK, rfl⟩ a ha b hb hab
    have ha : c a = K := ha
    have hb : c b = K := hb
    exact (hc a).1.prop (hc a).2 (by rw [ha, ← hb]; exact (hc b).2) hab
  · rintro ⟨K, hK, he⟩
    have : m K ∈ (∅ : Set V) := he ▸ hcm K hK
    exact this
  · intro v
    refine ⟨{w | c w = c v}, ⟨⟨_, hcA v, rfl⟩, rfl⟩, ?_⟩
    rintro C ⟨⟨K, hK, rfl⟩, hv⟩
    have hv : c v = K := hv
    rw [hv]
  · rintro C ⟨K, hK, rfl⟩
    refine ⟨m K, ⟨hcm K hK, K, hK, rfl⟩, ?_⟩
    rintro a ⟨ha, L, hL, rfl⟩
    have ha : c (m L) = K := ha
    rw [← ha, hcm L hL]

end KonigSpecialCases
