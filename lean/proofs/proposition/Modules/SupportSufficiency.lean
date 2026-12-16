import SupportCriterion

namespace AffineShrink

open Set

theorem minimal_support_exists {α : Type*} {P A : Set α} {cl : Set α → Set α}
    (hP : P.Finite) (hA : A ⊆ P) {r : α} (hr : r ∈ cl A) (hn : r ∉ A) :
    ∃ C ⊆ A, Support P cl r C := by
  obtain ⟨C,hC⟩ := exists_minimalFor_of_wellFoundedLT
    (fun C : Set α => C ⊆ A ∧ r ∈ cl C) (fun C => C.ncard) ⟨A,Subset.rfl,hr⟩
  refine ⟨C,hC.1.1,⟨fun x hx => ⟨hA (hC.1.1 hx),?_⟩,hC.1.2,?_⟩⟩
  · intro he
    exact hn ((mem_singleton_iff.mp he) ▸ hC.1.1 hx)
  · intro D hD hne hd
    have hlt := ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨hD,hne⟩)
      (hP.subset (hC.1.1.trans hA))
    exact (not_le_of_gt hlt) (hC.2 ⟨hD.trans hC.1.1,hd⟩ hlt.le)

theorem shrinkable_of_criterion {α : Type*} {P S : Set α} {cl : Set α → Set α}
    (hP : P.Finite) (extensive : ∀ A ⊆ P, A ⊆ cl A) (within : ∀ A, cl A ⊆ P)
    (mono : Monotone cl) (hempty : cl ∅ = ∅)
    (criterion : Criterion P cl S) : Shrinkable cl S := by
  classical
  have closedWithin (G : Set α) (hG : Closed cl G) : G ⊆ P := hG ▸ within G
  constructor
  · intro G hG hmiss
    have hGP := closedWithin G hG
    let A := G \ S
    have hAP : A ⊆ P := sdiff_subset.trans hGP
    apply (closed_iff_subset extensive hAP).2
    intro r hr
    by_contra hn
    have hrG : r ∈ G := hG ▸ mono (sdiff_subset : A ⊆ G) hr
    have hrS : r ∈ S := by
      by_contra ht
      exact hn ⟨hrG,ht⟩
    obtain ⟨C,hCA,hC⟩ := minimal_support_exists hP hAP hr hn
    rcases (criterion r C (within A hr) hC).1 hrS with hCS | ⟨_,hspan⟩
    · have hCempty : C = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => (hCA hx).2 (hCS hx))
      have H := hC.2.1
      rw [hCempty,hempty] at H
      exact H
    · have hSG : S ⊆ G := hspan.trans (hG ▸ mono (hCA.trans sdiff_subset))
      exact hmiss (inter_eq_right.mpr hSG)
  · intro G H hG hH hmeet hD
    let D := G \ S
    let A := D ∪ (H ∩ S)
    have hGP := closedWithin G hG
    have hHP := closedWithin H hH
    have hAP : A ⊆ P := union_subset (sdiff_subset.trans hGP) (inter_subset_left.trans hHP)
    have hsub (C : Set α) (hCA : C ⊆ A) (hdis : Disjoint C S) : C ⊆ D := by
      intro x hx
      exact (hCA hx).elim id (fun he => False.elim (Set.disjoint_left.mp hdis hx he.2))
    apply (closed_iff_subset extensive hAP).2
    intro r hr
    by_contra hn
    obtain ⟨C,hCA,hC⟩ := minimal_support_exists hP hAP hr hn
    obtain ⟨hinside,hout⟩ := criterion r C (within A hr) hC
    have hDsub (hCD : C ⊆ D) : r ∈ A := by
      have H := mono hCD hC.2.1
      have hDc : cl D = D := hD
      rw [hDc] at H
      exact Or.inl H
    by_cases hrS : r ∈ S
    · rcases hinside hrS with hCS | ⟨hdis,_⟩
      · have hCH : C ⊆ H := fun x hx =>
          (hCA hx).elim (fun hd => False.elim (hd.2 (hCS hx))) (fun hs => hs.1)
        exact hn (Or.inr ⟨hH ▸ mono hCH hC.2.1,hrS⟩)
      · exact hn (hDsub (hsub C hCA hdis))
    · by_cases hdis : Disjoint C S
      · exact hn (hDsub (hsub C hCA hdis))
      · obtain ⟨s,hs,hreplace⟩ := hout hrS (Set.not_disjoint_iff_nonempty_inter.mp hdis)
        obtain ⟨t,htG,htS⟩ := hmeet
        have hC' : (C \ {s}) ∪ {t} ⊆ G := by
          refine union_subset ?_ (singleton_subset_iff.mpr htG)
          intro x hx
          rcases hCA hx.1 with hxd | hxh
          · exact hxd.1
          · exact False.elim (hx.2 (hs ▸ (show x ∈ C ∩ S from ⟨hx.1,hxh.2⟩)))
        have hRG : r ∈ G := hG ▸ mono hC' (hreplace t htS)
        exact hn (Or.inl ⟨hRG,hrS⟩)

end AffineShrink
