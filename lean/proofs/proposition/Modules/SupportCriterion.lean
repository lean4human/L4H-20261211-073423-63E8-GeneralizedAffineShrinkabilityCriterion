import Mathlib

namespace AffineShrink

open Set

def Closed {α : Type*} (cl : Set α → Set α) (G : Set α) : Prop := cl G = G

def Shrinkable {α : Type*} (cl : Set α → Set α) (S : Set α) : Prop :=
  (∀ G, Closed cl G → G ∩ S ≠ S → Closed cl (G \ S)) ∧
  (∀ G H, Closed cl G → Closed cl H → (G ∩ S).Nonempty →
    Closed cl (G \ S) → Closed cl ((G \ S) ∪ (H ∩ S)))

def Support {α : Type*} (P : Set α) (cl : Set α → Set α) (r : α) (C : Set α) : Prop :=
  C ⊆ P \ {r} ∧ r ∈ cl C ∧ ∀ D ⊆ C, D ≠ C → r ∉ cl D

def Criterion {α : Type*} (P : Set α) (cl : Set α → Set α) (S : Set α) : Prop :=
  ∀ r C, r ∈ P → Support P cl r C →
    (r ∈ S → C ⊆ S ∨ (Disjoint C S ∧ S ⊆ cl C)) ∧
    (r ∉ S → (C ∩ S).Nonempty → ∃ s, C ∩ S = {s} ∧
      ∀ t ∈ S, r ∈ cl ((C \ {s}) ∪ {t}))

theorem closed_iff_subset {α : Type*} {P : Set α} {cl : Set α → Set α}
    (extensive : ∀ A ⊆ P, A ⊆ cl A) {G : Set α} (hG : G ⊆ P) :
    Closed cl G ↔ cl G ⊆ G :=
  ⟨fun h => h.le,fun h => h.antisymm (extensive G hG)⟩

theorem removal_spans {α : Type*} {P S : Set α} {cl : Set α → Set α}
    (extensive : ∀ A ⊆ P, A ⊆ cl A) (within : ∀ A, cl A ⊆ P)
    (mono : Monotone cl) (idem : ∀ A, Closed cl (cl A))
    (shrink : Shrinkable cl S) {G : Set α} (hG : Closed cl G)
    (hbad : ¬Closed cl (G \ S)) : S ⊆ cl (G \ S) := by
  let D := G \ S
  have hDc : cl D ⊆ G := hG ▸ mono (sdiff_subset : D ⊆ G)
  have hD : D ⊆ P := fun x hx => within G (hG.symm ▸ (show x ∈ G from hx.1))
  have hD_eq : cl D \ S = D := by
    apply Subset.antisymm
    · intro x hx
      exact ⟨hDc hx.1,hx.2⟩
    · intro x hx
      exact ⟨extensive D hD hx,hx.2⟩
  by_contra hn
  obtain ⟨x,hx,hxo⟩ := Set.not_subset.mp hn
  have hnS : cl D ∩ S ≠ S := fun h => hxo ((h.symm ▸ hx : x ∈ cl D ∩ S).1)
  have H := shrink.1 (cl D) (idem _) hnS
  rw [hD_eq] at H
  exact hbad H

theorem support_generator_extreme {α : Type*} {P : Set α} {cl : Set α → Set α}
    (extensive : ∀ A ⊆ P, A ⊆ cl A) (mono : Monotone cl)
    (idem : ∀ A, Closed cl (cl A)) {r c : α} {C : Set α}
    (hC : Support P cl r C) (hc : c ∈ C) :
    c ∉ cl (C \ {c}) := by
  intro he
  let D := C \ {c}
  have hD : D ⊆ C := sdiff_subset
  have hn : D ≠ C := fun h => (h.symm ▸ hc : c ∈ D).2 rfl
  have hP : D ⊆ P := fun _ hx => (hC.1 (hD hx)).1
  have hsub : C ⊆ cl D := by
    intro x hx
    by_cases h : x = c
    · exact h.symm ▸ he
    · exact extensive D hP ⟨hx,h⟩
  have H := mono hsub hC.2.1
  exact hC.2.2 D hD hn ((idem D) ▸ H)

theorem support_removal_closed {α : Type*} {P S : Set α} {cl : Set α → Set α}
    (extensive : ∀ A ⊆ P, A ⊆ cl A) (within : ∀ A, cl A ⊆ P)
    (mono : Monotone cl) (idem : ∀ A, Closed cl (cl A))
    (extreme : ∀ A ⊆ P, ∀ c ∈ A, c ∉ cl (A \ {c}) → c ∉ cl (cl A \ {c}))
    (shrink : Shrinkable cl S) {r c : α} {C A : Set α}
    (hC : Support P cl r C) (hA : A ⊆ C) (hc : c ∈ A) (hcS : c ∈ S) :
    Closed cl (cl A \ S) := by
  by_contra hbad
  have hc₀ := support_generator_extreme extensive mono idem hC (hA hc)
  have hsub : A \ {c} ⊆ C \ {c} := fun _ hx => ⟨hA hx.1,hx.2⟩
  have hnc : c ∉ cl (A \ {c}) := fun h => hc₀ (mono hsub h)
  have hAP : A ⊆ P := fun _ hx => (hC.1 (hA hx)).1
  have hcc := extreme A hAP c hc hnc
  have hsd : cl A \ S ⊆ cl A \ {c} := fun x hx =>
    ⟨hx.1,fun he => hx.2 ((mem_singleton_iff.mp he).symm ▸ hcS)⟩
  exact hcc (mono hsd (removal_spans extensive within mono idem shrink (idem A) hbad hcS))

theorem criterion_of_shrinkable {α : Type*} {P S : Set α} {cl : Set α → Set α}
    (extensive : ∀ A ⊆ P, A ⊆ cl A) (within : ∀ A, cl A ⊆ P)
    (mono : Monotone cl) (idem : ∀ A, Closed cl (cl A))
    (extreme : ∀ A ⊆ P, ∀ c ∈ A, c ∉ cl (A \ {c}) → c ∉ cl (cl A \ {c}))
    (hS : S ⊆ P) (shrink : Shrinkable cl S) :
    Criterion P cl S := by
  classical
  intro r C hr hC
  have hCP : C ⊆ P := fun _ hx => (hC.1 hx).1
  have hCG := extensive C hCP
  constructor
  · intro hrS
    by_cases hsub : C ⊆ S
    · exact Or.inl hsub
    right
    by_cases hdis : Disjoint C S
    · refine ⟨hdis,?_⟩
      by_contra hn
      obtain ⟨t,ht,htg⟩ := Set.not_subset.mp hn
      have hmiss : cl C ∩ S ≠ S := fun eq => htg ((eq.symm ▸ ht : t ∈ cl C ∩ S).1)
      have hcl := shrink.1 _ (idem C) hmiss
      have hcD : C ⊆ cl C \ S := fun _ hx => ⟨hCG hx, fun hy => Set.disjoint_left.mp hdis hx hy⟩
      exact ((hcl ▸ mono hcD hC.2.1 : r ∈ cl C \ S).2) hrS
    · obtain ⟨s,hs,hsS⟩ := Set.not_disjoint_iff.mp hdis
      let A := C ∩ S
      have hA : A ⊆ C := inter_subset_left
      have hnA : A ≠ C := fun eq => hsub (eq ▸ (inter_subset_right : A ⊆ S))
      have hnr : r ∉ cl A := hC.2.2 A hA hnA
      have hD := support_removal_closed extensive within mono idem extreme shrink hC
        (Subset.rfl : C ⊆ C) hs hsS
      have hnon : (cl C ∩ S).Nonempty := ⟨s,hCG hs,hsS⟩
      have hnew := shrink.2 (cl C) (cl A) (idem C) (idem A) hnon hD
      have hcontain : C ⊆ (cl C \ S) ∪ (cl A ∩ S) := by
        intro x hx
        by_cases hxS : x ∈ S
        · exact Or.inr ⟨extensive A (hA.trans hCP) ⟨hx,hxS⟩,hxS⟩
        · exact Or.inl ⟨hCG hx,hxS⟩
      have H := mono hcontain hC.2.1
      change cl _ = _ at hnew
      rw [hnew] at H
      exact False.elim (H.elim (fun h => h.2 hrS) (fun h => hnr h.1))
  · intro hrS hnon
    obtain ⟨s,hs,hsS⟩ := hnon
    have heq : C ∩ S = {s} := by
      apply Subset.antisymm _ (singleton_subset_iff.mpr (show s ∈ C ∩ S from ⟨hs,hsS⟩))
      intro t ht
      by_contra hn
      let A := C \ {s}
      have hA : A ⊆ C := sdiff_subset
      have htA : t ∈ A := ⟨ht.1,hn⟩
      have hneq : A ≠ C := fun he => (he.symm ▸ hs : s ∈ A).2 rfl
      have hnr : r ∉ cl A := hC.2.2 A hA hneq
      have hD := support_removal_closed extensive within mono idem extreme shrink hC hA htA ht.2
      have hnonA : (cl A ∩ S).Nonempty := ⟨t,extensive A (hA.trans hCP) htA,ht.2⟩
      have hnew := shrink.2 (cl A) (cl C) (idem A) (idem C) hnonA hD
      have hcontain : C ⊆ (cl A \ S) ∪ (cl C ∩ S) := by
        intro x hx
        by_cases hxS : x ∈ S
        · exact Or.inr ⟨hCG hx,hxS⟩
        · have hxs : x ≠ s := fun hx' => hxS (hx'.symm ▸ hsS)
          exact Or.inl ⟨extensive A (hA.trans hCP) ⟨hx,hxs⟩,hxS⟩
      have H := mono hcontain hC.2.1
      change cl _ = _ at hnew
      rw [hnew] at H
      exact H.elim (fun h => hnr h.1) (fun h => hrS h.2)
    refine ⟨s,heq,?_⟩
    intro t ht
    let A := (C \ {s}) ∪ {t}
    have hAP : A ⊆ P := union_subset (sdiff_subset.trans hCP) (singleton_subset_iff.mpr (hS ht))
    have hLag : A ⊆ cl A := extensive A hAP
    by_contra hnr
    have hsNot : s ∉ cl A := by
      intro hsIn
      have hCA : C ⊆ cl A := by
        intro x hx
        by_cases hxs : x = s
        · exact hxs.symm ▸ hsIn
        · exact hLag (Or.inl ⟨hx,hxs⟩)
      have H := mono hCA hC.2.1
      exact hnr ((idem A) ▸ H)
    have hD : Closed cl (cl A \ S) := by
      by_contra hbad
      have H := removal_spans extensive within mono idem shrink (idem A) hbad hsS
      have hi := mono (sdiff_subset : cl A \ S ⊆ cl A)
      have hiEq : cl (cl A) = cl A := idem A
      rw [hiEq] at hi
      exact hsNot (hi H)
    have hnonA : (cl A ∩ S).Nonempty := ⟨t,hLag (Or.inr rfl),ht⟩
    have hnew := shrink.2 (cl A) (cl C) (idem A) (idem C) hnonA hD
    have hcontain : C ⊆ (cl A \ S) ∪ (cl C ∩ S) := by
      intro x hx
      by_cases hxS : x ∈ S
      · exact Or.inr ⟨hCG hx,hxS⟩
      · have hxs : x ≠ s := fun h => hxS (h.symm ▸ hsS)
        exact Or.inl ⟨hLag (Or.inl ⟨hx,hxs⟩),hxS⟩
    have H := mono hcontain hC.2.1
    change cl _ = _ at hnew
    rw [hnew] at H
    exact H.elim (fun h => hnr h.1) (fun h => hrS h.2)

end AffineShrink
