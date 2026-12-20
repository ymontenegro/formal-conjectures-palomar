/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import EdgeRanks.Connector
public import EdgeRanks.Network

@[expose] public section

namespace LovaszPathRemoval.Edge

open SimpleGraph
open scoped Classical

variable {V W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
variable {F D E S : Set V} {x y b c : V} {P : G.Walk x y} {i j k : ℕ}

/-- Only the edges of the specified walk have to survive. -/
theorem join_image {f : W → V} {a b : W} (p : H.Walk a b)
    (he : ∀ u v, s(u,v) ∈ p.edgeSet → G.Adj (f u) (f v)) :
    Join G (f '' {w | w ∈ p.support}) (f a) (f b) := by
  induction p with
  | nil => exact ⟨⟨_, by simp, rfl⟩, ⟨_, by simp, rfl⟩, RIn.rfl'⟩
  | @cons u v w h p ih =>
    have hp := ih (fun a b hab => he a b (List.mem_cons.mpr (.inr hab)))
    have hsub : f '' {w | w ∈ p.support} ⊆ f '' {z | z ∈ (Walk.cons h p).support} := by
      rintro _ ⟨a,ha,rfl⟩
      exact ⟨a, List.mem_cons.mpr (.inr ha), rfl⟩
    have hu : f u ∈ f '' {z | z ∈ (Walk.cons h p).support} := ⟨u, by simp, rfl⟩
    exact ⟨hu, hsub hp.2.1, (RIn.single hu (hsub hp.1)
      (he _ _ (List.mem_cons.mpr (.inl rfl)))).trans (hp.2.2.mono hsub)⟩

/-- One extra index is dedicated to the detour. The remaining indices
are the actual requests, so pairs that occur several times use one route. -/
theorem realize [Fintype W] (hg : H.IsKConnected k) {f : W → V}
    (hinj : Function.Injective f) (hf : ∀ u v, H.Adj u v → G.Adj (f u) (f v))
    (hF : Set.range f = F) (hi : P.toSubgraph.IsInduced) (hv : Visits P (F \ E) i j)
    (U : Finset V) (R : Finset (V × V)) (hU : (U : Set V) ⊆ F) (hE : E ⊆ (U : Set V))
    (ha : P.getVert i ∉ U) (hd : P.getVert j ∉ U)
    (hends : ∀ z ∈ R, z.1 ∈ U ∧ z.2 ∈ U) (hsz : 16 * (R.card + 1) + (U.card + 2) ≤ k)
    (hb : b ∈ U) (hbe : b ∉ E) (he : G.Adj b c) :
    ∃ (Q : G.Walk x y) (C : Set V) (M : V → V → Set V),
      Detour P Q C (F \ E) ∧ C ⊆ F ∧ (G.deleteEdges Q.edgeSet).Adj b c ∧
      Network (G.deleteEdges Q.edgeSet) F C (U : Set V) R M := by
  have hpre (z : V) (hz : z ∈ F) : ∃ w, f w = z := by rw [← hF] at hz; exact hz
  obtain ⟨b₀, hb₀⟩ := hpre b (hU hb)
  have : Nonempty W := ⟨b₀⟩
  let g := Function.invFun f
  have hgf (w) : g (f w) = w := Function.leftInverse_invFun hinj w
  have hfg (z) (hz : z ∈ F) : f (g z) = z := by
    obtain ⟨w, rfl⟩ := hpre _ hz
    rw [hgf]
  let I := Option ↥R
  let r := Fintype.card I
  let e : Fin r ≃ I := (Fintype.equivFin I).symm
  let l : Fin r := e.symm none
  let pair (z : Fin r) : V × V := (e z).elim (P.getVert i, P.getVert j) Subtype.val
  let s (z) := g (pair z).1
  let t (z) := g (pair z).2
  let T := (insert (P.getVert i) (insert (P.getVert j) U)).image g
  have hT (z) (hz : z ∈ U) : g z ∈ T :=
    Finset.mem_image.mpr ⟨z, by simp [hz], rfl⟩
  have hTU (w) (hw : f w ∈ U) : w ∈ T := hgf w ▸ hT _ hw
  have hst (z) : s z ∈ T ∧ t z ∈ T := by
    unfold s t pair
    cases e z with
    | none =>
      exact ⟨Finset.mem_image.mpr ⟨P.getVert i, by simp, rfl⟩,
        Finset.mem_image.mpr ⟨P.getVert j, by simp, rfl⟩⟩
    | some a =>
      exact ⟨hT _ (hends _ a.property).1, hT _ (hends _ a.property).2⟩
  have hs : 16 * r + T.card ≤ k := by
    have h1 := Finset.card_insert_le (P.getVert i) (insert (P.getVert j) U)
    have h2 := Finset.card_insert_le (P.getVert j) U
    have h3 : T.card ≤ (insert (P.getVert i) (insert (P.getVert j) U)).card := Finset.card_image_le
    have h4 : r = R.card + 1 := by simp [r,I]
    omega
  have hall (w) : f w ∈ F := hF ▸ (show f w ∈ Set.range f from ⟨w,rfl⟩)
  have free (w) (hw : w ∉ T) : f w ∈ F \ E :=
    ⟨hall w, fun he => hw (hTU _ (hE he))⟩
  have h1 : f (s l) = P.getVert i := by
    simpa [s,pair,l] using hfg _ hv.2.2.1.1
  have h2 : f (t l) = P.getVert j := by
    simpa [t,pair,l] using hfg _ hv.2.2.2.1.1
  have ne1 (w) (h : f w ∈ U) : w ≠ s l := fun e => ha ((congrArg f e).trans h1 ▸ h)
  have ne2 (w) (h : f w ∈ U) : w ≠ t l := fun e => hd ((congrArg f e).trans h2 ▸ h)
  have hb' : f b₀ ∈ U := hb₀.symm ▸ hb
  obtain ⟨Q,C,p,hC,hq,_,hdis,hres,_,hbc,havoid,hedge⟩ :=
    routed_detour_image (S := ∅) hg hinj hf (by simp) hi hv s t T hst hs free l h1 h2
      (hTU _ hb') (ne1 _ hb') (ne2 _ hb') ⟨hall _, by rwa [hb₀]⟩ (by rwa [hb₀])
  rw [hb₀] at hbc
  let idx (a d : V) (h : (a,d) ∈ R) := e.symm (some ⟨(a,d),h⟩)
  let M (a d : V) := if h : (a,d) ∈ R then f '' {w | w ∈ (p (idx a d h)).support} else ∅
  have fst (a d : V) (h : (a,d) ∈ R) : f (s (idx a d h)) = a := by
    simpa [s,pair,idx] using hfg a (hU (hends _ h).1)
  have snd (a d : V) (h : (a,d) ∈ R) : f (t (idx a d h)) = d := by
    simpa [t,pair,idx] using hfg d (hU (hends _ h).2)
  have mem (a d : V) (h : (a,d) ∈ R) (z) (hz : z ∈ M a d) :
      ∃ w ∈ (p (idx a d h)).support, f w = z := by
    simpa [M,h] using hz
  refine ⟨Q,C,M,hq,?_,hbc,fun a d h => hends _ h,?_,?_,?_,?_,?_⟩
  · rw [hC]
    rintro _ ⟨w,_,rfl⟩
    exact hall w
  · intro z hz
    obtain ⟨w, rfl⟩ := hpre _ (hU hz)
    exact havoid w (hTU w hz) (ne1 w hz) (ne2 w hz)
  · intro a d h z hz
    obtain ⟨w,_,rfl⟩ := mem a d h z hz
    exact hall w
  · intro a d h
    have hn : idx a d h ≠ l := by simp [idx,l]
    have hj := join_image (p (idx a d h)) (hedge _ hn)
    rw [fst a d h,snd a d h] at hj
    simpa [M,h] using hj
  · intro a d h z hz hu
    obtain ⟨w, hw, rfl⟩ := mem a d h z hz
    exact (hres _ w hw (hTU w hu)).imp (fun e => (congrArg f e).trans (fst _ _ h))
      (fun e => (congrArg f e).trans (snd _ _ h))
  · intro a d a' d' h h' hne z hz hz'
    obtain ⟨w, hw, rfl⟩ := mem a d h z hz
    obtain ⟨w', hw', ew⟩ := mem a' d' h' _ hz'
    have hn : idx a d h ≠ idx a' d' h' := by
      intro e'
      exact hne (congrArg Subtype.val (Option.some.inj (e.symm.injective e')))
    have hr := (hdis _ _ hn w hw (hinj ew ▸ hw')).1
    rcases hr with rfl|rfl
    · rw [fst]
      exact (hends _ h).1
    · rw [snd]
      exact (hends _ h).2

end LovaszPathRemoval.Edge
