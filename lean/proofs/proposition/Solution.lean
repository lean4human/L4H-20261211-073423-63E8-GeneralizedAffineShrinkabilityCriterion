import Target
import SupportSufficiency
import AffineClosure

open Set AffineShrink

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro d P Q hP hQ _ hdis S hS _ _
  let cl := relativeClosure P Q
  have ext : ∀ A ⊆ P, A ⊆ cl A := relative_extensive P Q
  have within : ∀ A, cl A ⊆ P := fun _ => inter_subset_left
  have mono : Monotone cl := relative_mono P Q
  have idem : ∀ A, AffineShrink.Closed cl (cl A) := relative_idem P Q
  have empty : cl ∅=∅ := by
    change P ∩ convexHull ℝ (∅ ∪ Q) = ∅
    rw [empty_union]
    exact disjoint_iff_inter_eq_empty.mp hdis
  have hExt : ∀ A ⊆ P, ∀ c ∈ A, c ∉ cl (A \ {c}) → c ∉ cl (cl A \ {c}) :=
    fun A hA => extreme_of_generator P Q A (hP.subset hA) hQ hA
  have supp (r : Fin d → ℝ) (hr : r∈P) (C : Set (Fin d → ℝ)) :
      Support P cl r C ↔
        C ⊆ P \ {r} ∧ r ∈ convexHull ℝ (C∪Q) ∧
          ∀ D ⊆ C, D ≠ C → r ∉ convexHull ℝ (D∪Q) := by
    unfold Support
    change (C ⊆ P \ {r} ∧ (r∈P ∧ r∈convexHull ℝ (C∪Q)) ∧
      ∀ D ⊆ C, D ≠ C → ¬(r∈P ∧ r∈convexHull ℝ (D∪Q))) ↔ _
    simp only [hr,true_and]
  change Shrinkable cl S ↔ _
  constructor
  · intro h r C hr hC
    have H := criterion_of_shrinkable ext within mono idem hExt hS h r C hr ((supp r hr C).2 hC)
    constructor
    · intro hrs
      rcases H.1 hrs with Hs | ⟨hd,hspan⟩
      · exact Or.inl Hs
      · exact Or.inr ⟨hd,fun x hx => (hspan hx).2⟩
    · intro hrs hnon
      obtain ⟨s,hs,hswap⟩ := H.2 hrs hnon
      exact ⟨s,hs,fun t ht => (hswap t ht).2⟩
  · intro h
    apply shrinkable_of_criterion hP ext within mono empty
    intro r C hr hC
    have H := h r C hr ((supp r hr C).1 hC)
    constructor
    · intro hrs
      rcases H.1 hrs with Hs | ⟨hd,hspan⟩
      · exact Or.inl Hs
      · exact Or.inr ⟨hd,fun x hx => ⟨hS hx,hspan hx⟩⟩
    · intro hrs hnon
      obtain ⟨s,hs,hswap⟩ := H.2 hrs hnon
      exact ⟨s,hs,fun t ht => ⟨hr,hswap t ht⟩⟩
