/-
Copyright 2026 Yerko Montenegro.
Licensed under the Apache License, Version 2.0.
-/
module

public import LacunaryHyperbolicCone.ThinTriangles
public import LacunaryHyperbolicCone.Bridge
public import LacunaryHyperbolicCone.FourPointThin

@[expose] public section

noncomputable section
namespace LacunaryHyperbolic

namespace Hyperbolicity
open Relators Assembly CellGeometry
variable {R : ℕ → Word} (hR : ClassicalData R)
local instance : NormedGroup (HR R) := (pgen (hrels R)).normedGroup
local notation "P" => pgen (hrels R)
local notation "iH" => Bridge.iso hR
include hR

lemma iso_word (w : Word) : iH ((P).wordProd w) = ev (sg hR) w := by
  rw [Bridge.wordProd_eq]
  exact Bridge.iso_evh hR w

lemma hr_dist (x y : HR R) : dist x y = (len (sg hR) (iH x⁻¹ * iH y) : ℝ) := by
  change ((P).wordLength (x⁻¹ * y) : ℝ) = _
  rw [Bridge.wordLength_eq, map_mul, map_inv]

lemma geodesic_between (x y : HR R) : ∃ w : Word,
    Geo (sg hR) w ∧ x * (P).wordProd w = y := by
  obtain ⟨w, hw, hg, -⟩ := exists_geo (hgen hR) (iH (x⁻¹ * y))
  refine ⟨w, hg, ?_⟩
  apply (iH).injective
  rw [map_mul, iso_word, hw, map_mul, map_inv]
  group

lemma metric_word (x : HR R) (w : Word) (hw : Geo (sg hR) w) :
    dist x (x * (P).wordProd w) = w.length := by
  rw [hr_dist hR, map_mul, map_inv, inv_mul_cancel_left, iso_word, hw.len_eq]

lemma prefix_between (x : HR R) (u v : Word) (hw : Geo (sg hR) (u ++ v)) :
    Between x (x * (P).wordProd (u ++ v)) (x * (P).wordProd u) := by
  have h₁ := metric_word hR x u hw.left
  have h₂ := metric_word hR (x * (P).wordProd u) v hw.right
  have h₃ := metric_word hR x (u ++ v) hw
  rw [Group.Generators.wordProd_append, ← mul_assoc] at h₃ ⊢
  unfold Between
  rw [h₁,h₂,h₃,List.length_append,Nat.cast_add]

lemma metric_integer_point (o y : HR R) (k : ℕ) (hk : (k : ℝ) ≤ dist o y) :
    ∃ p, Between o y p ∧ dist o p = k := by
  obtain ⟨w, hw, he⟩ := geodesic_between hR o y
  have hl := metric_word hR o w hw
  rw [he] at hl
  have hk' : k ≤ w.length := by exact_mod_cast (hk.trans_eq hl)
  refine ⟨o * (P).wordProd (w.take k), ?_, ?_⟩
  · have hb := prefix_between hR o (w.take k) (w.drop k) (by simpa using hw)
    simpa [he] using hb
  · rw [metric_word hR _ _ (by
      have hh : Geo (sg hR) (w.take k ++ w.drop k) := by simpa using hw
      exact hh.left), List.length_take, Nat.min_eq_left hk']

lemma metric_segment_word (o y p : HR R) (hb : Between o y p) :
    ∃ u v : Word, Geo (sg hR) (u ++ v) ∧ o * (P).wordProd (u ++ v) = y ∧
      o * (P).wordProd u = p := by
  obtain ⟨u, hu, heu⟩ := geodesic_between hR o p
  obtain ⟨v, hv, hev⟩ := geodesic_between hR p y
  have he : o * (P).wordProd (u ++ v) = y := by
    rw [Group.Generators.wordProd_append, ← mul_assoc, heu, hev]
  have hlu := metric_word hR o u hu
  have hlv := metric_word hR p v hv
  rw [heu] at hlu
  rw [hev] at hlv
  have hlen : len (sg hR) (ev (sg hR) (u ++ v)) = (u ++ v).length := by
    have hd : dist o y = (len (sg hR) (ev (sg hR) (u ++ v)) : ℝ) := by
      rw [← he, hr_dist hR, map_mul, map_inv, inv_mul_cancel_left, iso_word]
    unfold Between at hb
    rw [hlu,hlv,hd] at hb
    exact_mod_cast (by simpa using hb.symm :
      (len (sg hR) (ev (sg hR) (u ++ v)) : ℝ) = ((u ++ v).length : ℝ))
  refine ⟨u,v,?_,he,heu⟩
  intro t ht
  have hl := len_le (sg hR) t
  rw [ht,hlen] at hl
  exact hl

lemma iso_end {x y : HR R} {w : Word} (h : x * (P).wordProd w = y) :
    iH x * ev (sg hR) w = iH y := by
  rw [← iso_word, ← map_mul, h]

omit hR in
lemma between_symm {x y p : HR R} (h : Between x y p) : Between y x p := by
  unfold Between at *
  rw [dist_comm y p, dist_comm p x, dist_comm y x]
  linarith

/-- Thinness for words, translated to metric segments of `HR`. -/
theorem metric_thin (c : ℝ)
    (ht : ∀ (R : ℕ → Word) (hR : ClassicalData R),
      StrictMono (fun n ↦ (R n).length) → (∀ n, 1000 ≤ (R n).length) →
      ∀ n x y z α β γ,
        Geo (sg hR) α → Geo (sg hR) β → Geo (sg hR) γ →
        x * ev (sg hR) α = y → y * ev (sg hR) β = z → z * ev (sg hR) γ = x →
        (len (sg hR) x : ℝ) ≤ c * (R (n+1)).length →
        (len (sg hR) y : ℝ) ≤ c * (R (n+1)).length →
        (len (sg hR) z : ℝ) ≤ c * (R (n+1)).length →
        ∀ u v, α = u ++ v → ∃ u' v',
          (β = u' ++ v' ∧ len (sg hR) ((x * ev (sg hR) u)⁻¹ * (y * ev (sg hR) u')) ≤ (R n).length) ∨
          (γ = u' ++ v' ∧ len (sg hR) ((x * ev (sg hR) u)⁻¹ * (z * ev (sg hR) u')) ≤ (R n).length))
    (hmono : StrictMono (fun n ↦ (R n).length)) (hlong : ∀ n, 1000 ≤ (R n).length)
    (n : ℕ) (o x y : HR R)
    (ho : ((P).wordLength o : ℝ) ≤ c * (R (n+1)).length)
    (hx : ((P).wordLength x : ℝ) ≤ c * (R (n+1)).length)
    (hy : ((P).wordLength y : ℝ) ≤ c * (R (n+1)).length)
    (p : HR R) (hp : Between o y p) :
    ∃ q, (Between o x q ∨ Between x y q) ∧ dist p q ≤ (R n).length := by
  obtain ⟨u,v,ha,hea,heu⟩ := metric_segment_word hR o y p hp
  obtain ⟨β,hb,heb⟩ := geodesic_between hR y x
  obtain ⟨γ,hg,heg⟩ := geodesic_between hR x o
  rw [Bridge.wordLength_eq hR] at ho hx hy
  obtain ⟨u',v',hh | hh⟩ := ht R hR hmono hlong n (iH o) (iH y) (iH x)
    (u ++ v) β γ ha hb hg (iso_end hR hea) (iso_end hR heb) (iso_end hR heg)
    ho hy hx u v rfl
  · refine ⟨y * (P).wordProd u', Or.inr ?_, ?_⟩
    · apply between_symm
      have h := prefix_between hR y u' v' (hh.1 ▸ hb)
      simpa [← hh.1, heb] using h
    · have hd := hh.2
      rw [iso_end hR heu, ← iso_word, ← map_mul] at hd
      rw [hr_dist hR, map_inv]
      exact_mod_cast hd
  · refine ⟨x * (P).wordProd u', Or.inl ?_, ?_⟩
    · apply between_symm
      have h := prefix_between hR x u' v' (hh.1 ▸ hg)
      simpa [← hh.1, heg] using h
    · have hd := hh.2
      rw [iso_end hR heu, ← iso_word, ← map_mul] at hd
      rw [hr_dist hR, map_inv]
      exact_mod_cast hd

omit hR
/-- Local hyperbolicity from thin triangles, with error `10 rₙ`. -/
theorem localHyperbolicity : Assembly.LocalHyperbolicity := by
  obtain ⟨c,hc,ht⟩ := Thin.thinTriangles
  refine ⟨10,c,by norm_num,hc,?_⟩
  intro R hR hm hl n
  let : NormedGroup (HR R) := (pgen (hrels R)).normedGroup
  let S : Set (HR R) := {x | ((pgen (hrels R)).wordLength x : ℝ) ≤ c * rl R (n+1)}
  have hthin := four_point_of_local_thin S (rl R n) (by
    have h := hl n
    dsimp [rl]
    norm_cast
    omega)
    (fun o _ y _ k hk ↦ metric_integer_point hR o y k hk)
    (fun o ho x hx y hy p hp ↦ metric_thin hR c ht hm hl n o x y ho hx hy p hp)
  intro x y z w hx hy hz hw
  exact hthin x hx y hy z hz w hw

end Hyperbolicity

end LacunaryHyperbolic
