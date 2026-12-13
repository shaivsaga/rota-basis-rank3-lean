/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Markus Pattung. Released under the Apache 2.0 license.
Adapted from Formal Conjectures for standalone verification.
The upstream material is licensed under Apache 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib

/-!
# Rota's basis conjecture for rank at most 3

We prove Rota's basis conjecture for matroids of rank `n ≤ 3` (W. Chan, 1995):
any `n` pairwise disjoint bases `B 0, ..., B (n - 1)` of a matroid of rank `n ≤ 3`
have `n` pairwise disjoint transversal bases `C 0, ..., C (n - 1)` with
`(C i ∩ B j).ncard = 1` for all `i, j : Fin n`.
-/

@[expose] public section

namespace RotaBasisConjecture

open Function

/-! ### Elementary matroid and combinatorial helpers -/

private lemma triple_132 {α : Type*} (x y z : α) : ({x, y, z} : Set α) = {x, z, y} := by
  rw [Set.pair_comm y z]

private lemma triple_213 {α : Type*} (x y z : α) : ({x, y, z} : Set α) = {y, x, z} := by
  rw [Set.insert_comm]

private lemma triple_231 {α : Type*} (x y z : α) : ({x, y, z} : Set α) = {y, z, x} := by
  rw [Set.insert_comm, Set.pair_comm x z]

private lemma triple_312 {α : Type*} (x y z : α) : ({x, y, z} : Set α) = {z, x, y} := by
  rw [Set.pair_comm y z, Set.insert_comm]

private lemma triple_321 {α : Type*} (x y z : α) : ({x, y, z} : Set α) = {z, y, x} := by
  rw [Set.pair_comm y z, Set.insert_comm, Set.pair_comm x y]

private lemma encard_pair_le_two {α : Type*} (x y : α) : ({x, y} : Set α).encard ≤ 2 := by
  by_cases h : x = y
  · subst h
    simp
  · rw [Set.encard_pair h]

private lemma eRk_pair_le_two {α : Type*} {M : Matroid α} (x y : α) : M.eRk {x, y} ≤ 2 :=
  (M.eRk_le_encard {x, y}).trans (encard_pair_le_two x y)

private lemma ne_and_indep_of_closure_ne {α : Type*} {M : Matroid α} {x y : α}
    (hx : M.IsNonloop x) (hy : M.IsNonloop y) (h : M.closure {x} ≠ M.closure {y}) :
    x ≠ y ∧ M.Indep {x, y} := by
  have h' : ¬ (x = y ∨ ¬ M.Indep {x, y}) := mt (hx.closure_eq_closure_iff_eq_or_dep hy).mpr h
  exact ⟨fun heq => h' (Or.inl heq), Classical.byContradiction fun hdep => h' (Or.inr hdep)⟩

private lemma closure_ne_of_indep_pair {α : Type*} {M : Matroid α} {x y : α}
    (hxy : x ≠ y) (hind : M.Indep {x, y}) : M.closure {x} ≠ M.closure {y} := by
  have hx : M.IsNonloop x := hind.isNonloop_of_mem (by simp)
  have hy : M.IsNonloop y := hind.isNonloop_of_mem (by simp)
  rw [ne_eq, hx.closure_eq_closure_iff_eq_or_dep hy]
  exact not_or.mpr ⟨hxy, not_not.mpr hind⟩

private lemma closure_ne_of_isBase_mem {α : Type*} {M : Matroid α} {B : Set α}
    (hB : M.IsBase B) {x y : α} (hx : x ∈ B) (hy : y ∈ B) (hxy : x ≠ y) :
    M.closure {x} ≠ M.closure {y} :=
  closure_ne_of_indep_pair hxy (hB.indep.subset (Set.pair_subset hx hy))

private lemma closure_pair_eq_of_mem {α : Type*} {M : Matroid α} {x y u v : α}
    (hu : M.IsNonloop u) (hv : M.IsNonloop v) (huv : M.closure {u} ≠ M.closure {v})
    (huL : u ∈ M.closure {x, y}) (hvL : v ∈ M.closure {x, y}) :
    M.closure {u, v} = M.closure {x, y} := by
  have ⟨hne, hind⟩ := ne_and_indep_of_closure_ne hu hv huv
  have hrk : M.eRk {u, v} = 2 := by rw [hind.eRk_eq_encard, Set.encard_pair hne]
  have hfin : M.IsRkFinite {u, v} :=
    Matroid.eRk_lt_top_iff.mp (by rw [hrk]; exact ENat.natCast_lt_top 2)
  have hle : M.eRk (M.closure {x, y}) ≤ M.eRk {u, v} := by
    rw [Matroid.eRk_closure_eq, hrk]
    exact eRk_pair_le_two x y
  have hsub : ({u, v} : Set α) ⊆ M.closure {x, y} := Set.pair_subset huL hvL
  have hcl := hfin.closure_eq_closure_of_subset_of_eRk_ge_eRk hsub hle
  rwa [Matroid.closure_closure] at hcl

private lemma closure_pair_congr_left {α : Type*} {M : Matroid α} {x x' y : α}
    (h : M.closure {x} = M.closure {x'}) : M.closure {x, y} = M.closure {x', y} := by
  rw [← Set.singleton_union, ← Matroid.closure_union_closure_left_eq, h,
    Matroid.closure_union_closure_left_eq, Set.singleton_union]

private lemma isBase_pair_of_closure_ne {α : Type*} {M : Matroid α} (hr : M.eRank = 2)
    {x y : α} (hx : M.IsNonloop x) (hy : M.IsNonloop y) (hxy : M.closure {x} ≠ M.closure {y}) :
    M.IsBase {x, y} := by
  have ⟨hne, hind⟩ := ne_and_indep_of_closure_ne hx hy hxy
  exact hind.isBase_of_eRk_ge (Set.toFinite _) (by rw [hind.eRk_eq_encard, Set.encard_pair hne, hr])

private lemma isBase_triple_of_not_mem_closure {α : Type*} {M : Matroid α} (hr : M.eRank = 3)
    {x y z : α} (hx : M.IsNonloop x) (hy : M.IsNonloop y) (hz : M.IsNonloop z)
    (hxy : M.closure {x} ≠ M.closure {y}) (hzL : z ∉ M.closure {x, y}) :
    M.IsBase {x, y, z} := by
  have ⟨hne, hind⟩ := ne_and_indep_of_closure_ne hx hy hxy
  have hz_not_mem : z ∉ ({x, y} : Set α) := fun hmem =>
    hzL (M.subset_closure {x, y} (Set.pair_subset hx.mem_ground hy.mem_ground) hmem)
  have hind3 : M.Indep (insert z {x, y}) :=
    (hind.insert_indep_iff_of_notMem hz_not_mem).mpr ⟨hz.mem_ground, hzL⟩
  have hcard : (insert z ({x, y} : Set α)).encard = 3 := by
    rw [Set.encard_insert_of_notMem hz_not_mem, Set.encard_pair hne]
    rfl
  have heq : ({x, y, z} : Set α) = insert z {x, y} := by
    ext w
    simp [or_left_comm, or_comm]
  rw [heq]
  exact hind3.isBase_of_eRk_ge (Set.toFinite _) (by rw [hind3.eRk_eq_encard, hcard, hr])

private lemma not_all_mem_closure_pair {α : Type*} {M : Matroid α} (hr : M.eRank = 3)
    {B : Set α} (hB : M.IsBase B) {c₀ c₁ c₂ x y : α} (hBeq : B = {c₀, c₁, c₂}) :
    c₀ ∉ M.closure {x, y} ∨ c₁ ∉ M.closure {x, y} ∨ c₂ ∉ M.closure {x, y} := by
  by_contra h
  push Not at h
  have hsub : B ⊆ M.closure {x, y} := by
    rw [hBeq]
    intro w hw
    rcases hw with rfl | rfl | rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  have h1 := M.eRk_mono hsub
  rw [hB.eRk_eq_eRank, hr, Matroid.eRk_closure_eq] at h1
  have h2 : (3 : ℕ∞) ≤ 2 := h1.trans (eRk_pair_le_two x y)
  norm_num at h2

private lemma mem_closure_pair_left {α : Type*} {M : Matroid α} {x y : α}
    (hx : M.IsNonloop x) (hy : M.IsNonloop y) : x ∈ M.closure {x, y} :=
  M.subset_closure {x, y} (Set.pair_subset hx.mem_ground hy.mem_ground) (by simp)

private lemma mem_closure_pair_right {α : Type*} {M : Matroid α} {x y : α}
    (hx : M.IsNonloop x) (hy : M.IsNonloop y) : y ∈ M.closure {x, y} :=
  M.subset_closure {x, y} (Set.pair_subset hx.mem_ground hy.mem_ground) (by simp)

private lemma rank2_match {β : Type*} {a₀ a₁ b₀ b₁ : β}
    (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁) :
    (a₀ ≠ b₀ ∧ a₁ ≠ b₁) ∨ (a₀ ≠ b₁ ∧ a₁ ≠ b₀) := by
  by_cases h00 : a₀ = b₀
  · right
    exact ⟨fun h => hb (h00.symm.trans h), fun h => ha (h00.trans h.symm)⟩
  · by_cases h11 : a₁ = b₁
    · right
      exact ⟨fun h => ha (h.trans h11.symm), fun h => hb (h.symm.trans h11)⟩
    · left
      exact ⟨h00, h11⟩

private lemma match_three_aux {α β : Type*} (f : α → β)
    {a₀ a₁ a₂ u v w : α}
    (ha12 : f a₁ ≠ f a₂)
    (huv : f u ≠ f v) (huw : f u ≠ f w) (hvw : f v ≠ f w)
    (h0u : f a₀ ≠ f u) (h0v : f a₀ ≠ f v) :
    ∃ x y z, ({x, y, z} : Set α) = {u, v, w} ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      f a₀ ≠ f x ∧ f a₁ ≠ f y ∧ f a₂ ≠ f z := by
  have huv' : u ≠ v := fun h => huv (congrArg f h)
  have huw' : u ≠ w := fun h => huw (congrArg f h)
  have hvw' : v ≠ w := fun h => hvw (congrArg f h)
  by_cases h1 : f a₁ ≠ f v ∧ f a₂ ≠ f w
  · exact ⟨u, v, w, rfl, huv', huw', hvw', h0u, h1.1, h1.2⟩
  by_cases h2 : f a₁ ≠ f w ∧ f a₂ ≠ f v
  · exact ⟨u, w, v, triple_132 u w v, huw', huv', hvw'.symm, h0u, h2.1, h2.2⟩
  by_cases h3 : f a₁ ≠ f u ∧ f a₂ ≠ f w
  · exact ⟨v, u, w, triple_213 v u w, huv'.symm, hvw', huw', h0v, h3.1, h3.2⟩
  by_cases h4 : f a₁ ≠ f w ∧ f a₂ ≠ f u
  · exact ⟨v, w, u, triple_312 v w u, hvw', huv'.symm, huw'.symm, h0v, h4.1, h4.2⟩
  exfalso
  by_cases h1w : f a₁ = f w
  · exact h1 ⟨fun h => hvw (h.symm.trans h1w), fun h => ha12 (h1w.trans h.symm)⟩
  · have h2v : f a₂ = f v := Classical.byContradiction fun hn => h2 ⟨h1w, hn⟩
    have h2u : f a₂ = f u := Classical.byContradiction fun hn => h4 ⟨h1w, hn⟩
    exact huv (h2u.symm.trans h2v)

private lemma match_three_ne {α β : Type*} (f : α → β)
    {a₀ a₁ a₂ b₀ b₁ b₂ : α}
    (ha12 : f a₁ ≠ f a₂)
    (hb01 : f b₀ ≠ f b₁) (hb02 : f b₀ ≠ f b₂) (hb12 : f b₁ ≠ f b₂) :
    ∃ x y z, ({x, y, z} : Set α) = {b₀, b₁, b₂} ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      f a₀ ≠ f x ∧ f a₁ ≠ f y ∧ f a₂ ≠ f z := by
  by_cases h0 : f a₀ = f b₀
  · obtain ⟨x, y, z, hset, hxy, hxz, hyz, hx, hy, hz⟩ :=
      match_three_aux f ha12 hb12 hb01.symm hb02.symm (h0 ▸ hb01) (h0 ▸ hb02)
    exact ⟨x, y, z, hset.trans (triple_312 b₁ b₂ b₀), hxy, hxz, hyz, hx, hy, hz⟩
  · by_cases h1 : f a₀ = f b₁
    · obtain ⟨x, y, z, hset, hxy, hxz, hyz, hx, hy, hz⟩ :=
        match_three_aux f ha12 hb02 hb01 hb12.symm (h1 ▸ hb01.symm) (h1 ▸ hb12)
      exact ⟨x, y, z, hset.trans (triple_132 b₀ b₂ b₁), hxy, hxz, hyz, hx, hy, hz⟩
    · exact match_three_aux f ha12 hb01 hb02 hb12 h0 h1

private lemma hall_three_bool (p00 p01 p02 p10 p11 p12 p20 p21 p22 : Bool)
    (h0 : !p00 || !p01 || !p02) (h1 : !p10 || !p11 || !p12) (h2 : !p20 || !p21 || !p22) :
    ((!p00 && !p11 && !p22) || (!p00 && !p12 && !p21) ||
     (!p01 && !p10 && !p22) || (!p01 && !p12 && !p20) ||
     (!p02 && !p10 && !p21) || (!p02 && !p11 && !p20)) ||
    (((p00 && p01 && p10 && p11) || (p00 && p02 && p10 && p12) || (p01 && p02 && p11 && p12)) ||
     ((p00 && p01 && p20 && p21) || (p00 && p02 && p20 && p22) || (p01 && p02 && p21 && p22)) ||
     ((p10 && p11 && p20 && p21) || (p10 && p12 && p20 && p22) || (p11 && p12 && p21 && p22))) ||
    ((p00 && p10 && p20) || (p01 && p11 && p21) || (p02 && p12 && p22)) := by
  revert p00 p01 p02 p10 p11 p12 p20 p21 p22 h0 h1 h2
  decide

private lemma hall_three {α : Type*} (S₀ S₁ S₂ : Set α) {c₀ c₁ c₂ : α}
    (hc01 : c₀ ≠ c₁) (hc02 : c₀ ≠ c₂) (hc12 : c₁ ≠ c₂)
    (h0 : c₀ ∉ S₀ ∨ c₁ ∉ S₀ ∨ c₂ ∉ S₀)
    (h1 : c₀ ∉ S₁ ∨ c₁ ∉ S₁ ∨ c₂ ∉ S₁)
    (h2 : c₀ ∉ S₂ ∨ c₁ ∉ S₂ ∨ c₂ ∉ S₂) :
    (∃ x y z, ({x, y, z} : Set α) = {c₀, c₁, c₂} ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      x ∉ S₀ ∧ y ∉ S₁ ∧ z ∉ S₂) ∨
    (∃ x y z, ({x, y, z} : Set α) = {c₀, c₁, c₂} ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ((x ∈ S₀ ∧ y ∈ S₀ ∧ x ∈ S₁ ∧ y ∈ S₁) ∨
       (x ∈ S₀ ∧ y ∈ S₀ ∧ x ∈ S₂ ∧ y ∈ S₂) ∨
       (x ∈ S₁ ∧ y ∈ S₁ ∧ x ∈ S₂ ∧ y ∈ S₂))) ∨
    (∃ x y z, ({x, y, z} : Set α) = {c₀, c₁, c₂} ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      x ∈ S₀ ∧ x ∈ S₁ ∧ x ∈ S₂) := by
  classical
  have hb := hall_three_bool
    (decide (c₀ ∈ S₀)) (decide (c₁ ∈ S₀)) (decide (c₂ ∈ S₀))
    (decide (c₀ ∈ S₁)) (decide (c₁ ∈ S₁)) (decide (c₂ ∈ S₁))
    (decide (c₀ ∈ S₂)) (decide (c₁ ∈ S₂)) (decide (c₂ ∈ S₂))
    (by simpa [Bool.or_eq_true, or_assoc] using h0)
    (by simpa [Bool.or_eq_true, or_assoc] using h1)
    (by simpa [Bool.or_eq_true, or_assoc] using h2)
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not] at hb
  rcases hb with ((hm | ho1) | ho2)
  · left
    rcases hm with (((((h | h) | h) | h) | h) | h)
    · exact ⟨c₀, c₁, c₂, rfl, hc01, hc02, hc12, h.1.1, h.1.2, h.2⟩
    · exact ⟨c₀, c₂, c₁, triple_132 c₀ c₂ c₁, hc02, hc01, hc12.symm, h.1.1, h.1.2, h.2⟩
    · exact ⟨c₁, c₀, c₂, triple_213 c₁ c₀ c₂, hc01.symm, hc12, hc02, h.1.1, h.1.2, h.2⟩
    · exact ⟨c₁, c₂, c₀, triple_312 c₁ c₂ c₀, hc12, hc01.symm, hc02.symm, h.1.1, h.1.2, h.2⟩
    · exact ⟨c₂, c₀, c₁, triple_231 c₂ c₀ c₁, hc02.symm, hc12.symm, hc01, h.1.1, h.1.2, h.2⟩
    · exact ⟨c₂, c₁, c₀, triple_321 c₂ c₁ c₀, hc12.symm, hc02.symm, hc01.symm, h.1.1, h.1.2, h.2⟩
  · right; left
    rcases ho1 with (((h | h) | h) | ((h | h) | h)) | ((h | h) | h)
    · exact ⟨c₀, c₁, c₂, rfl, hc01, hc02, hc12, Or.inl ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩⟩
    · exact ⟨c₀, c₂, c₁, triple_132 c₀ c₂ c₁, hc02, hc01, hc12.symm, Or.inl ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩⟩
    · exact ⟨c₁, c₂, c₀, triple_312 c₁ c₂ c₀, hc12, hc01.symm, hc02.symm, Or.inl ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩⟩
    · exact ⟨c₀, c₁, c₂, rfl, hc01, hc02, hc12, Or.inr (Or.inl ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩)⟩
    · exact ⟨c₀, c₂, c₁, triple_132 c₀ c₂ c₁, hc02, hc01, hc12.symm, Or.inr (Or.inl ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩)⟩
    · exact ⟨c₁, c₂, c₀, triple_312 c₁ c₂ c₀, hc12, hc01.symm, hc02.symm, Or.inr (Or.inl ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩)⟩
    · exact ⟨c₀, c₁, c₂, rfl, hc01, hc02, hc12, Or.inr (Or.inr ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩)⟩
    · exact ⟨c₀, c₂, c₁, triple_132 c₀ c₂ c₁, hc02, hc01, hc12.symm, Or.inr (Or.inr ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩)⟩
    · exact ⟨c₁, c₂, c₀, triple_312 c₁ c₂ c₀, hc12, hc01.symm, hc02.symm, Or.inr (Or.inr ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩)⟩
  · right; right
    rcases ho2 with (h | h) | h
    · exact ⟨c₀, c₁, c₂, rfl, hc01, hc02, hc12, h.1.1, h.1.2, h.2⟩
    · exact ⟨c₁, c₀, c₂, triple_213 c₁ c₀ c₂, hc01.symm, hc12, hc02, h.1.1, h.1.2, h.2⟩
    · exact ⟨c₂, c₀, c₁, triple_231 c₂ c₀ c₁, hc02.symm, hc12.symm, hc01, h.1.1, h.1.2, h.2⟩

/-! ### Constructing transversal bases for `n = 2` and `n = 3` -/

private lemma mk_transversal_two {α : Type*} {M : Matroid α} {B : Fin 2 → Set α}
    (hdisj : Pairwise (Disjoint on B))
    {a₀ a₁ b₀ b₁ : α}
    (hB0 : B 0 = {a₀, a₁}) (hB1 : B 1 = {b₀, b₁})
    (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁)
    (hC0 : M.IsBase {a₀, b₀}) (hC1 : M.IsBase {a₁, b₁}) :
    ∃ C : Fin 2 → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
      ∀ i j, (C i ∩ B j).ncard = 1 := by
  have hd01 : Disjoint ({a₀, a₁} : Set α) {b₀, b₁} := by
    rw [← hB0, ← hB1]
    exact hdisj (by decide)
  have hab : ∀ x ∈ ({a₀, a₁} : Set α), ∀ y ∈ ({b₀, b₁} : Set α), x ≠ y := by
    intro x hx y hy hxy
    exact Set.disjoint_left.mp hd01 hx (hxy ▸ hy)
  have ha0b0 : a₀ ≠ b₀ := hab a₀ (by simp) b₀ (by simp)
  have ha0b1 : a₀ ≠ b₁ := hab a₀ (by simp) b₁ (by simp)
  have ha1b0 : a₁ ≠ b₀ := hab a₁ (by simp) b₀ (by simp)
  have ha1b1 : a₁ ≠ b₁ := hab a₁ (by simp) b₁ (by simp)
  have fin2_eq : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  let C : Fin 2 → Set α := fun i => match i with | 0 => {a₀, b₀} | 1 => {a₁, b₁}
  refine ⟨C, ?_, ?_, ?_⟩
  · intro i
    rcases fin2_eq i with rfl | rfl
    · exact hC0
    · exact hC1
  · intro i j hij
    rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl
    · exact (hij rfl).elim
    · change Disjoint ({a₀, b₀} : Set α) {a₁, b₁}
      rw [Set.disjoint_left]
      intro x hx hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with h | h <;> first | exact ha h | exact ha0b1 h | exact ha1b0 h.symm | exact hb h
    · change Disjoint ({a₁, b₁} : Set α) {a₀, b₀}
      rw [Set.disjoint_left]
      intro x hx hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with h | h <;> first | exact ha h.symm | exact ha1b0 h | exact ha0b1 h.symm | exact hb h.symm
    · exact (hij rfl).elim
  · intro i j
    rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl
    · have : C 0 ∩ B 0 = {a₀} := by
        rw [hB0]; ext x; simp only [C, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        aesop
      rw [this, Set.ncard_singleton]
    · have : C 0 ∩ B 1 = {b₀} := by
        rw [hB1]; ext x; simp only [C, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        aesop
      rw [this, Set.ncard_singleton]
    · have : C 1 ∩ B 0 = {a₁} := by
        rw [hB0]; ext x; simp only [C, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        aesop
      rw [this, Set.ncard_singleton]
    · have : C 1 ∩ B 1 = {b₁} := by
        rw [hB1]; ext x; simp only [C, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        aesop
      rw [this, Set.ncard_singleton]

private lemma mk_transversal_three {α : Type*} {M : Matroid α} {B : Fin 3 → Set α}
    (hdisj : Pairwise (Disjoint on B))
    {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : α}
    (hB0 : B 0 = {a₀, a₁, a₂}) (hB1 : B 1 = {b₀, b₁, b₂}) (hB2 : B 2 = {c₀, c₁, c₂})
    (ha01 : a₀ ≠ a₁) (ha02 : a₀ ≠ a₂) (ha12 : a₁ ≠ a₂)
    (hb01 : b₀ ≠ b₁) (hb02 : b₀ ≠ b₂) (hb12 : b₁ ≠ b₂)
    (hc01 : c₀ ≠ c₁) (hc02 : c₀ ≠ c₂) (hc12 : c₁ ≠ c₂)
    (hC0 : M.IsBase {a₀, b₀, c₀}) (hC1 : M.IsBase {a₁, b₁, c₁}) (hC2 : M.IsBase {a₂, b₂, c₂}) :
    ∃ C : Fin 3 → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
      ∀ i j, (C i ∩ B j).ncard = 1 := by
  have hd01 : Disjoint ({a₀, a₁, a₂} : Set α) {b₀, b₁, b₂} := by
    rw [← hB0, ← hB1]; exact hdisj (by decide)
  have hd02 : Disjoint ({a₀, a₁, a₂} : Set α) {c₀, c₁, c₂} := by
    rw [← hB0, ← hB2]; exact hdisj (by decide)
  have hd12 : Disjoint ({b₀, b₁, b₂} : Set α) {c₀, c₁, c₂} := by
    rw [← hB1, ← hB2]; exact hdisj (by decide)
  have fin3_eq : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  let C : Fin 3 → Set α := fun i => match i with
    | 0 => {a₀, b₀, c₀}
    | 1 => {a₁, b₁, c₁}
    | 2 => {a₂, b₂, c₂}
  have hmemA : ∀ x, x ∈ ({a₀, a₁, a₂} : Set α) → x ∉ ({b₀, b₁, b₂} : Set α) ∧ x ∉ ({c₀, c₁, c₂} : Set α) :=
    fun x hx => ⟨Set.disjoint_left.mp hd01 hx, Set.disjoint_left.mp hd02 hx⟩
  have hmemB : ∀ x, x ∈ ({b₀, b₁, b₂} : Set α) → x ∉ ({a₀, a₁, a₂} : Set α) ∧ x ∉ ({c₀, c₁, c₂} : Set α) :=
    fun x hx => ⟨Set.disjoint_right.mp hd01 hx, Set.disjoint_left.mp hd12 hx⟩
  have hmemC : ∀ x, x ∈ ({c₀, c₁, c₂} : Set α) → x ∉ ({a₀, a₁, a₂} : Set α) ∧ x ∉ ({b₀, b₁, b₂} : Set α) :=
    fun x hx => ⟨Set.disjoint_right.mp hd02 hx, Set.disjoint_right.mp hd12 hx⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hC0
    · exact hC1
    · exact hC2
  · intro i j hij
    have disj_aux {a a' b b' c c' : α}
        (ha : a ∈ ({a₀, a₁, a₂} : Set α)) (ha' : a' ∈ ({a₀, a₁, a₂} : Set α)) (haa : a ≠ a')
        (hb : b ∈ ({b₀, b₁, b₂} : Set α)) (hb' : b' ∈ ({b₀, b₁, b₂} : Set α)) (hbb : b ≠ b')
        (hc : c ∈ ({c₀, c₁, c₂} : Set α)) (hc' : c' ∈ ({c₀, c₁, c₂} : Set α)) (hcc : c ≠ c') :
        Disjoint ({a, b, c} : Set α) {a', b', c'} := by
      rw [Set.disjoint_left]
      intro x hx hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact haa rfl
      · exact (hmemA _ ha).1 hb'
      · exact (hmemA _ ha).2 hc'
      · exact (hmemB _ hb).1 ha'
      · exact hbb rfl
      · exact (hmemB _ hb).2 hc'
      · exact (hmemC _ hc).1 ha'
      · exact (hmemC _ hc).2 hb'
      · exact hcc rfl
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact disj_aux (by simp) (by simp) ha01 (by simp) (by simp) hb01 (by simp) (by simp) hc01
    · exact disj_aux (by simp) (by simp) ha02 (by simp) (by simp) hb02 (by simp) (by simp) hc02
    · exact disj_aux (by simp) (by simp) ha01.symm (by simp) (by simp) hb01.symm (by simp) (by simp) hc01.symm
    · exact (hij rfl).elim
    · exact disj_aux (by simp) (by simp) ha12 (by simp) (by simp) hb12 (by simp) (by simp) hc12
    · exact disj_aux (by simp) (by simp) ha02.symm (by simp) (by simp) hb02.symm (by simp) (by simp) hc02.symm
    · exact disj_aux (by simp) (by simp) ha12.symm (by simp) (by simp) hb12.symm (by simp) (by simp) hc12.symm
    · exact (hij rfl).elim
  · intro i j
    have inter_aux {a b c : α} {S : Set α} (hx : a ∈ S) (hbS : b ∉ S) (hcS : c ∉ S) :
        (({a, b, c} : Set α) ∩ S).ncard = 1 := by
      have : ({a, b, c} : Set α) ∩ S = {a} := by
        ext w
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl | rfl, hw⟩
          · rfl
          · exact (hbS hw).elim
          · exact (hcS hw).elim
        · rintro rfl
          exact ⟨Or.inl rfl, hx⟩
      rw [this, Set.ncard_singleton]
    have inter_aux2 {a b c : α} {S : Set α} (hx : b ∈ S) (haS : a ∉ S) (hcS : c ∉ S) :
        (({a, b, c} : Set α) ∩ S).ncard = 1 := by
      rw [triple_213 a b c]
      exact inter_aux hx haS hcS
    have inter_aux3 {a b c : α} {S : Set α} (hx : c ∈ S) (haS : a ∉ S) (hbS : b ∉ S) :
        (({a, b, c} : Set α) ∩ S).ncard = 1 := by
      rw [triple_312 a b c]
      exact inter_aux hx haS hbS
    rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl
    · rw [hB0]; exact inter_aux (by simp) (hmemB b₀ (by simp)).1 (hmemC c₀ (by simp)).1
    · rw [hB1]; exact inter_aux2 (by simp) (hmemA a₀ (by simp)).1 (hmemC c₀ (by simp)).2
    · rw [hB2]; exact inter_aux3 (by simp) (hmemA a₀ (by simp)).2 (hmemB b₀ (by simp)).2
    · rw [hB0]; exact inter_aux (by simp) (hmemB b₁ (by simp)).1 (hmemC c₁ (by simp)).1
    · rw [hB1]; exact inter_aux2 (by simp) (hmemA a₁ (by simp)).1 (hmemC c₁ (by simp)).2
    · rw [hB2]; exact inter_aux3 (by simp) (hmemA a₁ (by simp)).2 (hmemB b₁ (by simp)).2
    · rw [hB0]; exact inter_aux (by simp) (hmemB b₂ (by simp)).1 (hmemC c₂ (by simp)).1
    · rw [hB1]; exact inter_aux2 (by simp) (hmemA a₂ (by simp)).1 (hmemC c₂ (by simp)).2
    · rw [hB2]; exact inter_aux3 (by simp) (hmemA a₂ (by simp)).2 (hmemB b₂ (by simp)).2

/-! ### Rank-3 Case 1: a rank-2 flat meeting each of the three bases in 2 elements -/

private lemma solve_rank3_shared_line {α : Type*} {M : Matroid α}
    (hr : M.eRank = 3) {B : Fin 3 → Set α} (hB : ∀ i, M.IsBase (B i))
    (hdisj : Pairwise (Disjoint on B))
    {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ u v : α}
    (hB0 : B 0 = {a₀, a₁, a₂}) (hB1 : B 1 = {b₀, b₁, b₂}) (hB2 : B 2 = {c₀, c₁, c₂})
    (ha01 : a₀ ≠ a₁) (ha02 : a₀ ≠ a₂) (ha12 : a₁ ≠ a₂)
    (hb01 : b₀ ≠ b₁) (hb02 : b₀ ≠ b₂) (hb12 : b₁ ≠ b₂)
    (hc01 : c₀ ≠ c₁) (hc02 : c₀ ≠ c₂) (hc12 : c₁ ≠ c₂)
    (ha0L : a₀ ∈ M.closure {u, v}) (ha1L : a₁ ∈ M.closure {u, v})
    (hb0L : b₀ ∈ M.closure {u, v}) (hb1L : b₁ ∈ M.closure {u, v})
    (hc0L : c₀ ∈ M.closure {u, v}) (hc1L : c₁ ∈ M.closure {u, v}) :
    ∃ C : Fin 3 → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
      ∀ i j, (C i ∩ B j).ncard = 1 := by
  have ha0 : M.IsNonloop a₀ := (hB 0).indep.isNonloop_of_mem (by rw [hB0]; simp)
  have ha1 : M.IsNonloop a₁ := (hB 0).indep.isNonloop_of_mem (by rw [hB0]; simp)
  have ha2 : M.IsNonloop a₂ := (hB 0).indep.isNonloop_of_mem (by rw [hB0]; simp)
  have hb0 : M.IsNonloop b₀ := (hB 1).indep.isNonloop_of_mem (by rw [hB1]; simp)
  have hb1 : M.IsNonloop b₁ := (hB 1).indep.isNonloop_of_mem (by rw [hB1]; simp)
  have hb2 : M.IsNonloop b₂ := (hB 1).indep.isNonloop_of_mem (by rw [hB1]; simp)
  have hc0 : M.IsNonloop c₀ := (hB 2).indep.isNonloop_of_mem (by rw [hB2]; simp)
  have hc1 : M.IsNonloop c₁ := (hB 2).indep.isNonloop_of_mem (by rw [hB2]; simp)
  have hc2 : M.IsNonloop c₂ := (hB 2).indep.isNonloop_of_mem (by rw [hB2]; simp)
  have ha2L : a₂ ∉ M.closure {u, v} := by
    rcases not_all_mem_closure_pair hr (hB 0) hB0 (x := u) (y := v) with h | h | h
    · exact (h ha0L).elim
    · exact (h ha1L).elim
    · exact h
  have hb2L : b₂ ∉ M.closure {u, v} := by
    rcases not_all_mem_closure_pair hr (hB 1) hB1 (x := u) (y := v) with h | h | h
    · exact (h hb0L).elim
    · exact (h hb1L).elim
    · exact h
  have hc2L : c₂ ∉ M.closure {u, v} := by
    rcases not_all_mem_closure_pair hr (hB 2) hB2 (x := u) (y := v) with h | h | h
    · exact (h hc0L).elim
    · exact (h hc1L).elim
    · exact h
  have hca : M.closure {a₀} ≠ M.closure {a₁} :=
    closure_ne_of_isBase_mem (hB 0) (by rw [hB0]; simp) (by rw [hB0]; simp) ha01
  have hcb : M.closure {b₀} ≠ M.closure {b₁} :=
    closure_ne_of_isBase_mem (hB 1) (by rw [hB1]; simp) (by rw [hB1]; simp) hb01
  have hcc : M.closure {c₀} ≠ M.closure {c₁} :=
    closure_ne_of_isBase_mem (hB 2) (by rw [hB2]; simp) (by rw [hB2]; simp) hc01
  have solve_ordered : ∀ {x₀ x₁ y₀ y₁ : α},
      ({x₀, x₁, b₂} : Set α) = {b₀, b₁, b₂} → x₀ ≠ x₁ → x₀ ≠ b₂ → x₁ ≠ b₂ →
      ({y₀, y₁, c₂} : Set α) = {c₀, c₁, c₂} → y₀ ≠ y₁ → y₀ ≠ c₂ → y₁ ≠ c₂ →
      M.IsNonloop x₀ → M.IsNonloop x₁ → M.IsNonloop y₀ → M.IsNonloop y₁ →
      x₀ ∈ M.closure {u, v} → x₁ ∈ M.closure {u, v} →
      y₀ ∈ M.closure {u, v} → y₁ ∈ M.closure {u, v} →
      M.closure {a₀} ≠ M.closure {x₀} →
      M.closure {a₁} ≠ M.closure {y₀} →
      M.closure {x₁} ≠ M.closure {y₁} →
      ∃ C : Fin 3 → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
        ∀ i j, (C i ∩ B j).ncard = 1 := by
    intro x₀ x₁ y₀ y₁ hBx hx01 hx02 hx12 hCy hy01 hy02 hy12
      hnl_x0 hnl_x1 hnl_y0 hnl_y1 hx0L hx1L hy0L hy1L hne0 hne1 hne2
    have hL0 : M.closure {a₀, x₀} = M.closure {u, v} :=
      closure_pair_eq_of_mem ha0 hnl_x0 hne0 ha0L hx0L
    have hL1 : M.closure {a₁, y₀} = M.closure {u, v} :=
      closure_pair_eq_of_mem ha1 hnl_y0 hne1 ha1L hy0L
    have hL2 : M.closure {x₁, y₁} = M.closure {u, v} :=
      closure_pair_eq_of_mem hnl_x1 hnl_y1 hne2 hx1L hy1L
    have hC0 : M.IsBase {a₀, x₀, c₂} :=
      isBase_triple_of_not_mem_closure hr ha0 hnl_x0 hc2 hne0 (hL0 ▸ hc2L)
    have hC1 : M.IsBase {a₁, b₂, y₀} := by
      rw [triple_132 a₁ b₂ y₀]
      exact isBase_triple_of_not_mem_closure hr ha1 hnl_y0 hb2 hne1 (hL1 ▸ hb2L)
    have hC2 : M.IsBase {a₂, x₁, y₁} := by
      rw [triple_231 a₂ x₁ y₁]
      exact isBase_triple_of_not_mem_closure hr hnl_x1 hnl_y1 ha2 hne2 (hL2 ▸ ha2L)
    exact mk_transversal_three hdisj hB0
      (hB1.trans (hBx.symm.trans (triple_132 x₀ x₁ b₂)))
      (hB2.trans (hCy.symm.trans (triple_312 y₀ y₁ c₂)))
      ha01 ha02 ha12 hx02 hx01 hx12.symm hy02.symm hy12.symm hy01 hC0 hC1 hC2
  rcases rank2_match hca hcb with ⟨h00, h11⟩ | ⟨h01, h10⟩
  · rcases rank2_match h11 hcc with ⟨h1c0, hb1c1⟩ | ⟨h1c1, hb1c0⟩
    · exact solve_ordered rfl hb01 hb02 hb12 rfl hc01 hc02 hc12
        hb0 hb1 hc0 hc1 hb0L hb1L hc0L hc1L h00 h1c0 hb1c1
    · exact solve_ordered rfl hb01 hb02 hb12 (triple_213 c₁ c₀ c₂)
        hc01.symm hc12 hc02 hb0 hb1 hc1 hc0 hb0L hb1L hc1L hc0L h00 h1c1 hb1c0
  · rcases rank2_match h10 hcc with ⟨h1c0, hb0c1⟩ | ⟨h1c1, hb0c0⟩
    · exact solve_ordered (triple_213 b₁ b₀ b₂)
        hb01.symm hb12 hb02 rfl hc01 hc02 hc12 hb1 hb0 hc0 hc1 hb1L hb0L hc0L hc1L h01 h1c0 hb0c1
    · exact solve_ordered (triple_213 b₁ b₀ b₂)
        hb01.symm hb12 hb02 (triple_213 c₁ c₀ c₂)
        hc01.symm hc12 hc02 hb1 hb0 hc1 hc0 hb1L hb0L hc1L hc0L h01 h1c1 hb0c0

/-! ### Rank-3 Hall step: either finish directly (or via shared line), or get a concurrent point -/

private lemma hall_or_concurrent {α : Type*} {M : Matroid α}
    (hr : M.eRank = 3) {B : Fin 3 → Set α} (hB : ∀ i, M.IsBase (B i))
    (hdisj : Pairwise (Disjoint on B))
    {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : α}
    (hB0 : B 0 = {a₀, a₁, a₂}) (hB1 : B 1 = {b₀, b₁, b₂}) (hB2 : B 2 = {c₀, c₁, c₂})
    (ha01 : a₀ ≠ a₁) (ha02 : a₀ ≠ a₂) (ha12 : a₁ ≠ a₂)
    (hb01 : b₀ ≠ b₁) (hb02 : b₀ ≠ b₂) (hb12 : b₁ ≠ b₂)
    (hc01 : c₀ ≠ c₁) (hc02 : c₀ ≠ c₂) (hc12 : c₁ ≠ c₂)
    (hp0 : M.closure {a₀} ≠ M.closure {b₀})
    (hp1 : M.closure {a₁} ≠ M.closure {b₁})
    (hp2 : M.closure {a₂} ≠ M.closure {b₂}) :
    (∃ C : Fin 3 → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
      ∀ i j, (C i ∩ B j).ncard = 1) ∨
    (∃ x y z, ({x, y, z} : Set α) = {c₀, c₁, c₂} ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      x ∈ M.closure {a₀, b₀} ∧ x ∈ M.closure {a₁, b₁} ∧ x ∈ M.closure {a₂, b₂}) := by
  have ha0 : M.IsNonloop a₀ := (hB 0).indep.isNonloop_of_mem (by rw [hB0]; simp)
  have ha1 : M.IsNonloop a₁ := (hB 0).indep.isNonloop_of_mem (by rw [hB0]; simp)
  have ha2 : M.IsNonloop a₂ := (hB 0).indep.isNonloop_of_mem (by rw [hB0]; simp)
  have hb0 : M.IsNonloop b₀ := (hB 1).indep.isNonloop_of_mem (by rw [hB1]; simp)
  have hb1 : M.IsNonloop b₁ := (hB 1).indep.isNonloop_of_mem (by rw [hB1]; simp)
  have hb2 : M.IsNonloop b₂ := (hB 1).indep.isNonloop_of_mem (by rw [hB1]; simp)
  rcases hall_three (M.closure {a₀, b₀}) (M.closure {a₁, b₁}) (M.closure {a₂, b₂})
      hc01 hc02 hc12
      (not_all_mem_closure_pair hr (hB 2) hB2)
      (not_all_mem_closure_pair hr (hB 2) hB2)
      (not_all_mem_closure_pair hr (hB 2) hB2) with
    ⟨x, y, z, hset, hxy, hxz, hyz, hx, hy, hz⟩ |
    ⟨x, y, z, hset, hxy, hxz, hyz, hshared⟩ |
    ⟨x, y, z, hset, hxy, hxz, hyz, hx0, hx1, hx2⟩
  · left
    have hB2' : B 2 = {x, y, z} := hB2.trans hset.symm
    have hnlx : M.IsNonloop x := (hB 2).indep.isNonloop_of_mem (by rw [hB2']; simp)
    have hnly : M.IsNonloop y := (hB 2).indep.isNonloop_of_mem (by rw [hB2']; simp)
    have hnlz : M.IsNonloop z := (hB 2).indep.isNonloop_of_mem (by rw [hB2']; simp)
    exact mk_transversal_three hdisj hB0 hB1 hB2' ha01 ha02 ha12 hb01 hb02 hb12 hxy hxz hyz
      (isBase_triple_of_not_mem_closure hr ha0 hb0 hnlx hp0 hx)
      (isBase_triple_of_not_mem_closure hr ha1 hb1 hnly hp1 hy)
      (isBase_triple_of_not_mem_closure hr ha2 hb2 hnlz hp2 hz)
  · left
    have hB2' : B 2 = {x, y, z} := hB2.trans hset.symm
    have hnlx : M.IsNonloop x := (hB 2).indep.isNonloop_of_mem (by rw [hB2']; simp)
    have hnly : M.IsNonloop y := (hB 2).indep.isNonloop_of_mem (by rw [hB2']; simp)
    have hclxy : M.closure {x} ≠ M.closure {y} :=
      closure_ne_of_isBase_mem (hB 2) (by rw [hB2']; simp) (by rw [hB2']; simp) hxy
    rcases hshared with ⟨hx0, hy0, hx1, hy1⟩ | ⟨hx0, hy0, hx2, hy2⟩ | ⟨hx1, hy1, hx2, hy2⟩
    · have hL0 := closure_pair_eq_of_mem hnlx hnly hclxy hx0 hy0
      have hL1 := closure_pair_eq_of_mem hnlx hnly hclxy hx1 hy1
      exact solve_rank3_shared_line hr hB hdisj hB0 hB1 hB2'
        ha01 ha02 ha12 hb01 hb02 hb12 hxy hxz hyz
        (hL0 ▸ mem_closure_pair_left ha0 hb0) (hL1 ▸ mem_closure_pair_left ha1 hb1)
        (hL0 ▸ mem_closure_pair_right ha0 hb0) (hL1 ▸ mem_closure_pair_right ha1 hb1)
        (mem_closure_pair_left hnlx hnly) (mem_closure_pair_right hnlx hnly)
    · have hL0 := closure_pair_eq_of_mem hnlx hnly hclxy hx0 hy0
      have hL2 := closure_pair_eq_of_mem hnlx hnly hclxy hx2 hy2
      exact solve_rank3_shared_line hr hB hdisj
        (hB0.trans (triple_132 a₀ a₁ a₂))
        (hB1.trans (triple_132 b₀ b₁ b₂))
        hB2'
        ha02 ha01 ha12.symm hb02 hb01 hb12.symm hxy hxz hyz
        (hL0 ▸ mem_closure_pair_left ha0 hb0) (hL2 ▸ mem_closure_pair_left ha2 hb2)
        (hL0 ▸ mem_closure_pair_right ha0 hb0) (hL2 ▸ mem_closure_pair_right ha2 hb2)
        (mem_closure_pair_left hnlx hnly) (mem_closure_pair_right hnlx hnly)
    · have hL1 := closure_pair_eq_of_mem hnlx hnly hclxy hx1 hy1
      have hL2 := closure_pair_eq_of_mem hnlx hnly hclxy hx2 hy2
      exact solve_rank3_shared_line hr hB hdisj
        (hB0.trans (triple_231 a₀ a₁ a₂))
        (hB1.trans (triple_231 b₀ b₁ b₂))
        hB2'
        ha12 ha01.symm ha02.symm hb12 hb01.symm hb02.symm hxy hxz hyz
        (hL1 ▸ mem_closure_pair_left ha1 hb1) (hL2 ▸ mem_closure_pair_left ha2 hb2)
        (hL1 ▸ mem_closure_pair_right ha1 hb1) (hL2 ▸ mem_closure_pair_right ha2 hb2)
        (mem_closure_pair_left hnlx hnly) (mem_closure_pair_right hnlx hnly)
  · right
    exact ⟨x, y, z, hset, hxy, hxz, hyz, hx0, hx1, hx2⟩

/-! ### Rank-3 Subcase 2a: two concurrent lines coincide -/

private lemma solve_rank3_two_eq_lines {α : Type*} {M : Matroid α}
    (hr : M.eRank = 3) {B : Fin 3 → Set α} (hB : ∀ i, M.IsBase (B i))
    (hdisj : Pairwise (Disjoint on B))
    {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : α}
    (hB0 : B 0 = {a₀, a₁, a₂}) (hB1 : B 1 = {b₀, b₁, b₂}) (hB2 : B 2 = {c₀, c₁, c₂})
    (ha01 : a₀ ≠ a₁) (ha02 : a₀ ≠ a₂) (ha12 : a₁ ≠ a₂)
    (hb01 : b₀ ≠ b₁) (hb02 : b₀ ≠ b₂) (hb12 : b₁ ≠ b₂)
    (hc01 : c₀ ≠ c₁) (hc02 : c₀ ≠ c₂) (hc12 : c₁ ≠ c₂)
    (hp0 : M.closure {a₀} ≠ M.closure {b₀})
    (hp1 : M.closure {a₁} ≠ M.closure {b₁})
    (heqL : M.closure {a₀, b₀} = M.closure {a₁, b₁})
    (hc0L : c₀ ∈ M.closure {a₀, b₀}) :
    ∃ C : Fin 3 → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
      ∀ i j, (C i ∩ B j).ncard = 1 := by
  have ha0 : M.IsNonloop a₀ := (hB 0).indep.isNonloop_of_mem (by rw [hB0]; simp)
  have ha1 : M.IsNonloop a₁ := (hB 0).indep.isNonloop_of_mem (by rw [hB0]; simp)
  have ha2 : M.IsNonloop a₂ := (hB 0).indep.isNonloop_of_mem (by rw [hB0]; simp)
  have hb0 : M.IsNonloop b₀ := (hB 1).indep.isNonloop_of_mem (by rw [hB1]; simp)
  have hb1 : M.IsNonloop b₁ := (hB 1).indep.isNonloop_of_mem (by rw [hB1]; simp)
  have hb2 : M.IsNonloop b₂ := (hB 1).indep.isNonloop_of_mem (by rw [hB1]; simp)
  have hc0 : M.IsNonloop c₀ := (hB 2).indep.isNonloop_of_mem (by rw [hB2]; simp)
  have ha0L : a₀ ∈ M.closure {a₀, b₀} := mem_closure_pair_left ha0 hb0
  have ha1L : a₁ ∈ M.closure {a₀, b₀} := heqL ▸ mem_closure_pair_left ha1 hb1
  have hb0L : b₀ ∈ M.closure {a₀, b₀} := mem_closure_pair_right ha0 hb0
  have hb1L : b₁ ∈ M.closure {a₀, b₀} := heqL ▸ mem_closure_pair_right ha1 hb1
  by_cases hc1L : c₁ ∈ M.closure {a₀, b₀}
  · exact solve_rank3_shared_line hr hB hdisj hB0 hB1 hB2
      ha01 ha02 ha12 hb01 hb02 hb12 hc01 hc02 hc12
      ha0L ha1L hb0L hb1L hc0L hc1L
  by_cases hc2L : c₂ ∈ M.closure {a₀, b₀}
  · exact solve_rank3_shared_line hr hB hdisj hB0 hB1
      (hB2.trans (triple_132 c₀ c₁ c₂))
      ha01 ha02 ha12 hb01 hb02 hb12 hc02 hc01 hc12.symm
      ha0L ha1L hb0L hb1L hc0L hc2L
  have ha2L : a₂ ∉ M.closure {a₀, b₀} := by
    rcases not_all_mem_closure_pair hr (hB 0) hB0 (x := a₀) (y := b₀) with h | h | h
    · exact (h ha0L).elim
    · exact (h ha1L).elim
    · exact h
  have hb2L : b₂ ∉ M.closure {a₀, b₀} := by
    rcases not_all_mem_closure_pair hr (hB 1) hB1 (x := a₀) (y := b₀) with h | h | h
    · exact (h hb0L).elim
    · exact (h hb1L).elim
    · exact h
  have hp0' : M.closure {a₀} ≠ M.closure {b₂} := fun h =>
    hb2L (M.closure_subset_closure_of_subset_closure (Set.singleton_subset_iff.mpr ha0L)
      (h ▸ M.mem_closure_self b₂ hb2.mem_ground))
  have hp2' : M.closure {a₂} ≠ M.closure {b₀} := fun h =>
    ha2L (M.closure_subset_closure_of_subset_closure (Set.singleton_subset_iff.mpr hb0L)
      (h.symm ▸ M.mem_closure_self a₂ ha2.mem_ground))
  rcases hall_or_concurrent hr hB hdisj hB0
      (hB1.trans (triple_321 b₀ b₁ b₂)) hB2
      ha01 ha02 ha12 hb12.symm hb02.symm hb01.symm hc01 hc02 hc12
      hp0' hp1 hp2' with hsol | ⟨x, y, z, hset, hxy, hxz, hyz, hx0, hx1, hx2⟩
  · exact hsol
  · exfalso
    have hxL : x ∈ M.closure {a₀, b₀} := heqL ▸ hx1
    have hxc0 : x = c₀ := by
      have hmem : x ∈ ({c₀, c₁, c₂} : Set α) := hset ▸ by simp
      rcases hmem with rfl | rfl | rfl
      · rfl
      · exact (hc1L hxL).elim
      · exact (hc2L hxL).elim
    rw [hxc0] at hx0 hx2
    have ha0c0 : M.closure {a₀} = M.closure {c₀} := by
      by_contra hne
      have hL : M.closure {a₀, c₀} = M.closure {a₀, b₂} :=
        closure_pair_eq_of_mem ha0 hc0 hne (mem_closure_pair_left ha0 hb2) hx0
      have hL' : M.closure {a₀, c₀} = M.closure {a₀, b₀} :=
        closure_pair_eq_of_mem ha0 hc0 hne ha0L hc0L
      have : b₂ ∈ M.closure {a₀, b₀} := hL' ▸ hL ▸ mem_closure_pair_right ha0 hb2
      exact hb2L this
    have hb0c0 : M.closure {b₀} = M.closure {c₀} := by
      by_contra hne
      have hL : M.closure {b₀, c₀} = M.closure {a₂, b₀} :=
        closure_pair_eq_of_mem hb0 hc0 hne (mem_closure_pair_right ha2 hb0) hx2
      have hL' : M.closure {b₀, c₀} = M.closure {a₀, b₀} :=
        closure_pair_eq_of_mem hb0 hc0 hne hb0L hc0L
      have : a₂ ∈ M.closure {a₀, b₀} := hL' ▸ hL ▸ mem_closure_pair_left ha2 hb0
      exact ha2L this
    exact hp0 (ha0c0.trans hb0c0.symm)

/-! ### Rank-3 Subcase 2b: three distinct concurrent lines -/

private lemma solve_rank3_distinct_concurrent {α : Type*} {M : Matroid α}
    (hr : M.eRank = 3) {B : Fin 3 → Set α} (hB : ∀ i, M.IsBase (B i))
    (hdisj : Pairwise (Disjoint on B))
    {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : α}
    (hB0 : B 0 = {a₀, a₁, a₂}) (hB1 : B 1 = {b₀, b₁, b₂}) (hB2 : B 2 = {c₀, c₁, c₂})
    (ha01 : a₀ ≠ a₁) (ha02 : a₀ ≠ a₂) (ha12 : a₁ ≠ a₂)
    (hb01 : b₀ ≠ b₁) (hb02 : b₀ ≠ b₂) (hb12 : b₁ ≠ b₂)
    (hc01 : c₀ ≠ c₁) (hc02 : c₀ ≠ c₂) (hc12 : c₁ ≠ c₂)
    (hp0 : M.closure {a₀} ≠ M.closure {b₀})
    (hp1 : M.closure {a₁} ≠ M.closure {b₁})
    (hp2 : M.closure {a₂} ≠ M.closure {b₂})
    (hL01 : M.closure {a₀, b₀} ≠ M.closure {a₁, b₁})
    (hL02 : M.closure {a₀, b₀} ≠ M.closure {a₂, b₂})
    (hL12 : M.closure {a₁, b₁} ≠ M.closure {a₂, b₂})
    (hc0_0 : c₀ ∈ M.closure {a₀, b₀})
    (hc0_1 : c₀ ∈ M.closure {a₁, b₁})
    (hc0_2 : c₀ ∈ M.closure {a₂, b₂})
    (hc1_2 : c₁ ∉ M.closure {a₂, b₂})
    (hc2_2 : c₂ ∉ M.closure {a₂, b₂}) :
    ∃ C : Fin 3 → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
      ∀ i j, (C i ∩ B j).ncard = 1 := by
  have ha0 : M.IsNonloop a₀ := (hB 0).indep.isNonloop_of_mem (by rw [hB0]; simp)
  have ha1 : M.IsNonloop a₁ := (hB 0).indep.isNonloop_of_mem (by rw [hB0]; simp)
  have ha2 : M.IsNonloop a₂ := (hB 0).indep.isNonloop_of_mem (by rw [hB0]; simp)
  have hb0 : M.IsNonloop b₀ := (hB 1).indep.isNonloop_of_mem (by rw [hB1]; simp)
  have hb1 : M.IsNonloop b₁ := (hB 1).indep.isNonloop_of_mem (by rw [hB1]; simp)
  have hb2 : M.IsNonloop b₂ := (hB 1).indep.isNonloop_of_mem (by rw [hB1]; simp)
  have hc0 : M.IsNonloop c₀ := (hB 2).indep.isNonloop_of_mem (by rw [hB2]; simp)
  have hc1 : M.IsNonloop c₁ := (hB 2).indep.isNonloop_of_mem (by rw [hB2]; simp)
  have hc2 : M.IsNonloop c₂ := (hB 2).indep.isNonloop_of_mem (by rw [hB2]; simp)
  have hca01 : M.closure {a₀} ≠ M.closure {a₁} :=
    closure_ne_of_isBase_mem (hB 0) (by rw [hB0]; simp) (by rw [hB0]; simp) ha01
  have hca02 : M.closure {a₀} ≠ M.closure {a₂} :=
    closure_ne_of_isBase_mem (hB 0) (by rw [hB0]; simp) (by rw [hB0]; simp) ha02
  have hca12 : M.closure {a₁} ≠ M.closure {a₂} :=
    closure_ne_of_isBase_mem (hB 0) (by rw [hB0]; simp) (by rw [hB0]; simp) ha12
  have hcb01 : M.closure {b₀} ≠ M.closure {b₁} :=
    closure_ne_of_isBase_mem (hB 1) (by rw [hB1]; simp) (by rw [hB1]; simp) hb01
  have hcb02 : M.closure {b₀} ≠ M.closure {b₂} :=
    closure_ne_of_isBase_mem (hB 1) (by rw [hB1]; simp) (by rw [hB1]; simp) hb02
  have hcb12 : M.closure {b₁} ≠ M.closure {b₂} :=
    closure_ne_of_isBase_mem (hB 1) (by rw [hB1]; simp) (by rw [hB1]; simp) hb12
  -- Helper for Subsubcase 2b-i: a₀ ∥ c₀ and b₁ ∥ c₀
  have solve_par : ∀ {u₀ u₁ v₀ v₁ : α},
      B 0 = {u₀, u₁, a₂} → B 1 = {v₀, v₁, b₂} →
      u₀ ≠ u₁ → u₀ ≠ a₂ → u₁ ≠ a₂ → v₀ ≠ v₁ → v₀ ≠ b₂ → v₁ ≠ b₂ →
      M.IsNonloop u₀ → M.IsNonloop u₁ → M.IsNonloop v₀ → M.IsNonloop v₁ →
      M.closure {u₀} ≠ M.closure {a₂} → M.closure {v₁} ≠ M.closure {b₂} →
      M.closure {v₀} ≠ M.closure {v₁} →
      M.closure {u₁} ≠ M.closure {v₁} →
      M.closure {u₀, v₀} ≠ M.closure {a₂, b₂} →
      c₀ ∈ M.closure {u₀, v₀} → c₀ ∈ M.closure {u₁, v₁} →
      M.closure {u₀} = M.closure {c₀} → M.closure {v₁} = M.closure {c₀} →
      ∃ C : Fin 3 → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
        ∀ i j, (C i ∩ B j).ncard = 1 := by
    intro u₀ u₁ v₀ v₁ hB0' hB1' hu01 hu02 hu12 hv01 hv02 hv12
      hnu0 hnu1 hnv0 hnv1 hu0a2 hv1b2 hv0v1 hu1v1 hLne hc0u0 hc0u1 hu0c hv1c
    have ha2c : M.closure {a₂} ≠ M.closure {c₀} := fun h => hu0a2 (hu0c.trans h.symm)
    have hb2c : M.closure {b₂} ≠ M.closure {c₀} := fun h => hv1b2 (hv1c.trans h.symm)
    have hv0c : M.closure {v₀} ≠ M.closure {c₀} := fun h => hv0v1 (h.trans hv1c.symm)
    have hL_a2c : M.closure {a₂, c₀} = M.closure {a₂, b₂} :=
      closure_pair_eq_of_mem ha2 hc0 ha2c (mem_closure_pair_left ha2 hb2) hc0_2
    have hv0_notL2 : v₀ ∉ M.closure {a₂, b₂} := by
      intro hv0L2
      have h1 := closure_pair_eq_of_mem hnv0 hc0 hv0c (mem_closure_pair_right hnu0 hnv0) hc0u0
      have h2 := closure_pair_eq_of_mem hnv0 hc0 hv0c hv0L2 hc0_2
      exact hLne (h1.symm.trans h2)
    have hC0 : M.IsBase {a₂, v₀, c₀} := by
      rw [triple_132 a₂ v₀ c₀]
      exact isBase_triple_of_not_mem_closure hr ha2 hc0 hnv0 ha2c (hL_a2c ▸ hv0_notL2)
    have hu0b2 : M.closure {u₀} ≠ M.closure {b₂} := fun h => hb2c (h.symm.trans hu0c)
    have hL_u0b2 : M.closure {u₀, b₂} = M.closure {a₂, b₂} := by
      rw [closure_pair_congr_left hu0c]
      exact closure_pair_eq_of_mem hc0 hb2 hb2c.symm hc0_2 (mem_closure_pair_right ha2 hb2)
    rcases not_all_mem_closure_pair hr (hB 2) hB2 (x := u₁) (y := v₁) with h | h | h
    · exact (h hc0u1).elim
    · have hC1 : M.IsBase {u₁, v₁, c₁} :=
        isBase_triple_of_not_mem_closure hr hnu1 hnv1 hc1 hu1v1 h
      have hC2 : M.IsBase {u₀, b₂, c₂} :=
        isBase_triple_of_not_mem_closure hr hnu0 hb2 hc2 hu0b2 (hL_u0b2 ▸ hc2_2)
      exact mk_transversal_three hdisj
        (hB0'.trans (triple_321 u₀ u₁ a₂))
        hB1' hB2
        hu12.symm hu02.symm hu01.symm hv01 hv02 hv12 hc01 hc02 hc12 hC0 hC1 hC2
    · have hC1 : M.IsBase {u₁, v₁, c₂} :=
        isBase_triple_of_not_mem_closure hr hnu1 hnv1 hc2 hu1v1 h
      have hC2 : M.IsBase {u₀, b₂, c₁} :=
        isBase_triple_of_not_mem_closure hr hnu0 hb2 hc1 hu0b2 (hL_u0b2 ▸ hc1_2)
      exact mk_transversal_three hdisj
        (hB0'.trans (triple_321 u₀ u₁ a₂))
        hB1' (hB2.trans (triple_132 c₀ c₁ c₂))
        hu12.symm hu02.symm hu01.symm hv01 hv02 hv12 hc02 hc01 hc12.symm hC0 hC1 hC2
  by_cases hpar0 : M.closure {a₀} = M.closure {c₀} ∧ M.closure {b₁} = M.closure {c₀}
  · exact solve_par hB0 hB1 ha01 ha02 ha12 hb01 hb02 hb12 ha0 ha1 hb0 hb1
      hca02 hcb12 hcb01 hp1 hL02 hc0_0 hc0_1 hpar0.1 hpar0.2
  by_cases hpar1 : M.closure {a₁} = M.closure {c₀} ∧ M.closure {b₀} = M.closure {c₀}
  · exact solve_par
      (hB0.trans (triple_213 a₀ a₁ a₂))
      (hB1.trans (triple_213 b₀ b₁ b₂))
      ha01.symm ha12 ha02 hb01.symm hb12 hb02 ha1 ha0 hb1 hb0
      hca12 hcb02 hcb01.symm hp0 hL12 hc0_1 hc0_0 hpar1.1 hpar1.2
  -- Subsubcase 2b-ii: swap b₀ ↔ b₁
  have hp0' : M.closure {a₀} ≠ M.closure {b₁} := by
    intro h
    have ha0c : M.closure {a₀} = M.closure {c₀} := by
      by_contra hne
      have h1 := closure_pair_eq_of_mem ha0 hc0 hne (mem_closure_pair_left ha0 hb0) hc0_0
      have ha0L1 : a₀ ∈ M.closure {a₁, b₁} :=
        M.closure_subset_closure_of_subset_closure
          (Set.singleton_subset_iff.mpr (mem_closure_pair_right ha1 hb1))
          (h ▸ M.mem_closure_self a₀ ha0.mem_ground)
      have h2 := closure_pair_eq_of_mem ha0 hc0 hne ha0L1 hc0_1
      exact hL01 (h1.symm.trans h2)
    exact hpar0 ⟨ha0c, h.symm.trans ha0c⟩
  have hp1' : M.closure {a₁} ≠ M.closure {b₀} := by
    intro h
    have ha1c : M.closure {a₁} = M.closure {c₀} := by
      by_contra hne
      have h1 := closure_pair_eq_of_mem ha1 hc0 hne (mem_closure_pair_left ha1 hb1) hc0_1
      have ha1L0 : a₁ ∈ M.closure {a₀, b₀} :=
        M.closure_subset_closure_of_subset_closure
          (Set.singleton_subset_iff.mpr (mem_closure_pair_right ha0 hb0))
          (h ▸ M.mem_closure_self a₁ ha1.mem_ground)
      have h2 := closure_pair_eq_of_mem ha1 hc0 hne ha1L0 hc0_0
      exact hL01 (h2.symm.trans h1)
    exact hpar1 ⟨ha1c, h.symm.trans ha1c⟩
  rcases hall_or_concurrent hr hB hdisj hB0
      (hB1.trans (triple_213 b₀ b₁ b₂)) hB2
      ha01 ha02 ha12 hb01.symm hb12 hb02 hc01 hc02 hc12
      hp0' hp1' hp2 with hsol | ⟨x, y, z, hset, hxy, hxz, hyz, hx0, hx1, hx2⟩
  · exact hsol
  · exfalso
    have hxc0 : x = c₀ := by
      have hmem : x ∈ ({c₀, c₁, c₂} : Set α) := hset ▸ by simp
      rcases hmem with rfl | rfl | rfl
      · rfl
      · exact (hc1_2 hx2).elim
      · exact (hc2_2 hx2).elim
    rw [hxc0] at hx0 hx1
    have h0_or : M.closure {a₀} = M.closure {c₀} ∨ M.closure {b₁} = M.closure {c₀} := by
      by_contra h
      push Not at h
      have h1 := closure_pair_eq_of_mem ha0 hc0 h.1 (mem_closure_pair_left ha0 hb0) hc0_0
      have h2 := closure_pair_eq_of_mem ha0 hc0 h.1 (mem_closure_pair_left ha0 hb1) hx0
      have hb1L0 : b₁ ∈ M.closure {a₀, b₀} := h1 ▸ h2 ▸ mem_closure_pair_right ha0 hb1
      have h3 := closure_pair_eq_of_mem hb1 hc0 h.2 hb1L0 hc0_0
      have h4 := closure_pair_eq_of_mem hb1 hc0 h.2 (mem_closure_pair_right ha1 hb1) hc0_1
      exact hL01 (h3.symm.trans h4)
    have h1_or : M.closure {a₁} = M.closure {c₀} ∨ M.closure {b₀} = M.closure {c₀} := by
      by_contra h
      push Not at h
      have h1 := closure_pair_eq_of_mem ha1 hc0 h.1 (mem_closure_pair_left ha1 hb1) hc0_1
      have h2 := closure_pair_eq_of_mem ha1 hc0 h.1 (mem_closure_pair_left ha1 hb0) hx1
      have hb0L1 : b₀ ∈ M.closure {a₁, b₁} := h1 ▸ h2 ▸ mem_closure_pair_right ha1 hb0
      have h3 := closure_pair_eq_of_mem hb0 hc0 h.2 hb0L1 hc0_1
      have h4 := closure_pair_eq_of_mem hb0 hc0 h.2 (mem_closure_pair_right ha0 hb0) hc0_0
      exact hL01 (h4.symm.trans h3)
    rcases h0_or with ha0c | hb1c <;> rcases h1_or with ha1c | hb0c
    · exact hca01 (ha0c.trans ha1c.symm)
    · exact hp0 (ha0c.trans hb0c.symm)
    · exact hp1 (ha1c.trans hb1c.symm)
    · exact hcb01 (hb0c.trans hb1c.symm)

/-! ### Main rank-3 solver and final theorem -/

private lemma rota_rank_three {α : Type*} (M : Matroid α) (hr : M.eRank = 3)
    (B : Fin 3 → Set α) (hB : ∀ i, M.IsBase (B i)) (hdisj : Pairwise (Disjoint on B)) :
    ∃ C : Fin 3 → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
      ∀ i j, (C i ∩ B j).ncard = 1 := by
  obtain ⟨a₀, a₁, a₂, ha01, ha02, ha12, hB0⟩ :=
    Set.encard_eq_three.mp ((hB 0).encard_eq_eRank.trans hr)
  obtain ⟨b₀', b₁', b₂', hb01', hb02', hb12', hB1'⟩ :=
    Set.encard_eq_three.mp ((hB 1).encard_eq_eRank.trans hr)
  obtain ⟨c₀', c₁', c₂', hc01', hc02', hc12', hB2'⟩ :=
    Set.encard_eq_three.mp ((hB 2).encard_eq_eRank.trans hr)
  have hca12 : M.closure {a₁} ≠ M.closure {a₂} :=
    closure_ne_of_isBase_mem (hB 0) (by rw [hB0]; simp) (by rw [hB0]; simp) ha12
  have hcb01' : M.closure {b₀'} ≠ M.closure {b₁'} :=
    closure_ne_of_isBase_mem (hB 1) (by rw [hB1']; simp) (by rw [hB1']; simp) hb01'
  have hcb02' : M.closure {b₀'} ≠ M.closure {b₂'} :=
    closure_ne_of_isBase_mem (hB 1) (by rw [hB1']; simp) (by rw [hB1']; simp) hb02'
  have hcb12' : M.closure {b₁'} ≠ M.closure {b₂'} :=
    closure_ne_of_isBase_mem (hB 1) (by rw [hB1']; simp) (by rw [hB1']; simp) hb12'
  obtain ⟨b₀, b₁, b₂, hB1_eq, hb01, hb02, hb12, hp0, hp1, hp2⟩ :=
    match_three_ne (fun x => M.closure {x}) hca12 hcb01' hcb02' hcb12'
  have hB1 : B 1 = {b₀, b₁, b₂} := hB1'.trans hB1_eq.symm
  rcases hall_or_concurrent hr hB hdisj hB0 hB1 hB2'
      ha01 ha02 ha12 hb01 hb02 hb12 hc01' hc02' hc12' hp0 hp1 hp2 with
    hsol | ⟨c₀, c₁, c₂, hB2_eq, hc01, hc02, hc12, hc0_0, hc0_1, hc0_2⟩
  · exact hsol
  have hB2 : B 2 = {c₀, c₁, c₂} := hB2'.trans hB2_eq.symm
  by_cases hL01 : M.closure {a₀, b₀} = M.closure {a₁, b₁}
  · exact solve_rank3_two_eq_lines hr hB hdisj hB0 hB1 hB2
      ha01 ha02 ha12 hb01 hb02 hb12 hc01 hc02 hc12 hp0 hp1 hL01 hc0_0
  by_cases hL02 : M.closure {a₀, b₀} = M.closure {a₂, b₂}
  · exact solve_rank3_two_eq_lines hr hB hdisj
      (hB0.trans (triple_132 a₀ a₁ a₂))
      (hB1.trans (triple_132 b₀ b₁ b₂)) hB2
      ha02 ha01 ha12.symm hb02 hb01 hb12.symm hc01 hc02 hc12 hp0 hp2 hL02 hc0_0
  by_cases hL12 : M.closure {a₁, b₁} = M.closure {a₂, b₂}
  · exact solve_rank3_two_eq_lines hr hB hdisj
      (hB0.trans (triple_231 a₀ a₁ a₂))
      (hB1.trans (triple_231 b₀ b₁ b₂)) hB2
      ha12 ha01.symm ha02.symm hb12 hb01.symm hb02.symm hc01 hc02 hc12 hp1 hp2 hL12 hc0_1
  -- All three lines are pairwise distinct; pick a line avoiding both c₁ and c₂
  have hc0 : M.IsNonloop c₀ := (hB 2).indep.isNonloop_of_mem (by rw [hB2]; simp)
  have hc1 : M.IsNonloop c₁ := (hB 2).indep.isNonloop_of_mem (by rw [hB2]; simp)
  have hc2 : M.IsNonloop c₂ := (hB 2).indep.isNonloop_of_mem (by rw [hB2]; simp)
  have hcc01 : M.closure {c₀} ≠ M.closure {c₁} :=
    closure_ne_of_isBase_mem (hB 2) (by rw [hB2]; simp) (by rw [hB2]; simp) hc01
  have hcc02 : M.closure {c₀} ≠ M.closure {c₂} :=
    closure_ne_of_isBase_mem (hB 2) (by rw [hB2]; simp) (by rw [hB2]; simp) hc02
  have at_most_one : ∀ {x : α}, M.IsNonloop x → M.closure {c₀} ≠ M.closure {x} →
      ∀ {u₀ v₀ u₁ v₁ : α}, M.closure {u₀, v₀} ≠ M.closure {u₁, v₁} →
      c₀ ∈ M.closure {u₀, v₀} → c₀ ∈ M.closure {u₁, v₁} →
      x ∈ M.closure {u₀, v₀} → x ∉ M.closure {u₁, v₁} := by
    intro x hnx hcx u₀ v₀ u₁ v₁ hne hc0u hc0v hxu hxv
    have h1 := closure_pair_eq_of_mem hc0 hnx hcx hc0u hxu
    have h2 := closure_pair_eq_of_mem hc0 hnx hcx hc0v hxv
    exact hne (h1.symm.trans h2)
  by_cases h2 : c₁ ∉ M.closure {a₂, b₂} ∧ c₂ ∉ M.closure {a₂, b₂}
  · exact solve_rank3_distinct_concurrent hr hB hdisj hB0 hB1 hB2
      ha01 ha02 ha12 hb01 hb02 hb12 hc01 hc02 hc12 hp0 hp1 hp2 hL01 hL02 hL12
      hc0_0 hc0_1 hc0_2 h2.1 h2.2
  by_cases h1 : c₁ ∉ M.closure {a₁, b₁} ∧ c₂ ∉ M.closure {a₁, b₁}
  · exact solve_rank3_distinct_concurrent hr hB hdisj
      (hB0.trans (triple_132 a₀ a₁ a₂))
      (hB1.trans (triple_132 b₀ b₁ b₂)) hB2
      ha02 ha01 ha12.symm hb02 hb01 hb12.symm hc01 hc02 hc12 hp0 hp2 hp1 hL02 hL01 (Ne.symm hL12)
      hc0_0 hc0_2 hc0_1 h1.1 h1.2
  have h0 : c₁ ∉ M.closure {a₀, b₀} ∧ c₂ ∉ M.closure {a₀, b₀} := by
    push Not at h2 h1
    constructor
    · intro hc1_0
      have hc1_1 : c₁ ∉ M.closure {a₁, b₁} := at_most_one hc1 hcc01 hL01 hc0_0 hc0_1 hc1_0
      have hc1_2 : c₁ ∉ M.closure {a₂, b₂} := at_most_one hc1 hcc01 hL02 hc0_0 hc0_2 hc1_0
      exact at_most_one hc2 hcc02 hL12 hc0_1 hc0_2 (h1 hc1_1) (h2 hc1_2)
    · intro hc2_0
      have hc2_1 : c₂ ∉ M.closure {a₁, b₁} := at_most_one hc2 hcc02 hL01 hc0_0 hc0_1 hc2_0
      have hc2_2 : c₂ ∉ M.closure {a₂, b₂} := at_most_one hc2 hcc02 hL02 hc0_0 hc0_2 hc2_0
      have hc1_1 : c₁ ∈ M.closure {a₁, b₁} := Classical.byContradiction fun hn => hc2_1 (h1 hn)
      have hc1_2 : c₁ ∈ M.closure {a₂, b₂} := Classical.byContradiction fun hn => hc2_2 (h2 hn)
      exact at_most_one hc1 hcc01 hL12 hc0_1 hc0_2 hc1_1 hc1_2
  exact solve_rank3_distinct_concurrent hr hB hdisj
    (hB0.trans (triple_231 a₀ a₁ a₂))
    (hB1.trans (triple_231 b₀ b₁ b₂)) hB2
    ha12 ha01.symm ha02.symm hb12 hb01.symm hb02.symm hc01 hc02 hc12 hp1 hp2 hp0 hL12 (Ne.symm hL01) (Ne.symm hL02)
    hc0_1 hc0_2 hc0_0 h0.1 h0.2

theorem rota_basis_conjecture.variants.rank_le_three {α : Type*} (M : Matroid α) (n : ℕ)
    (hn : n ≤ 3) (hr : M.eRank = n) (B : Fin n → Set α) (hB : ∀ i, M.IsBase (B i))
    (hdisj : Pairwise (Disjoint on B)) :
    ∃ C : Fin n → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
      ∀ i j, (C i ∩ B j).ncard = 1 := by
  have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  · refine ⟨B, hB, hdisj, fun i j => ?_⟩
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Set.inter_self, Set.ncard_def]
    have hcard : (B 0).encard = 1 := by
      simpa using (hB 0).encard_eq_eRank.trans hr
    rw [hcard]
    rfl
  · have hr2 : M.eRank = 2 := by simpa using hr
    obtain ⟨a₀, a₁, ha, hB0⟩ := Set.encard_eq_two.mp ((hB 0).encard_eq_eRank.trans hr2)
    obtain ⟨b₀, b₁, hb, hB1⟩ := Set.encard_eq_two.mp ((hB 1).encard_eq_eRank.trans hr2)
    have ha0 : M.IsNonloop a₀ := (hB 0).indep.isNonloop_of_mem (by rw [hB0]; simp)
    have ha1 : M.IsNonloop a₁ := (hB 0).indep.isNonloop_of_mem (by rw [hB0]; simp)
    have hb0 : M.IsNonloop b₀ := (hB 1).indep.isNonloop_of_mem (by rw [hB1]; simp)
    have hb1 : M.IsNonloop b₁ := (hB 1).indep.isNonloop_of_mem (by rw [hB1]; simp)
    have hca : M.closure {a₀} ≠ M.closure {a₁} :=
      closure_ne_of_isBase_mem (hB 0) (by rw [hB0]; simp) (by rw [hB0]; simp) ha
    have hcb : M.closure {b₀} ≠ M.closure {b₁} :=
      closure_ne_of_isBase_mem (hB 1) (by rw [hB1]; simp) (by rw [hB1]; simp) hb
    rcases rank2_match hca hcb with ⟨h00, h11⟩ | ⟨h01, h10⟩
    · exact mk_transversal_two hdisj hB0 hB1 ha hb
        (isBase_pair_of_closure_ne hr2 ha0 hb0 h00)
        (isBase_pair_of_closure_ne hr2 ha1 hb1 h11)
    · exact mk_transversal_two hdisj hB0 (hB1.trans (Set.pair_comm b₀ b₁)) ha hb.symm
        (isBase_pair_of_closure_ne hr2 ha0 hb1 h01)
        (isBase_pair_of_closure_ne hr2 ha1 hb0 h10)
  · exact rota_rank_three M (by simpa using hr) B hB hdisj

end RotaBasisConjecture
