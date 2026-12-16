import Mathlib

namespace AffineShrink

open Set

def relativeClosure {d : ℕ} (P Q A : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  P ∩ convexHull ℝ (A ∪ Q)

theorem relative_extensive {d : ℕ} (P Q A : Set (Fin d → ℝ)) (hA : A ⊆ P) :
    A ⊆ relativeClosure P Q A := fun _ hx => ⟨hA hx, subset_convexHull ℝ _ (Or.inl hx)⟩

theorem relative_mono {d : ℕ} (P Q : Set (Fin d → ℝ)) : Monotone (relativeClosure P Q) :=
  fun _ _ h _ hx => ⟨hx.1,convexHull_mono (union_subset_union_left _ h) hx.2⟩

theorem relative_idem {d : ℕ} (P Q A : Set (Fin d → ℝ)) :
    relativeClosure P Q (relativeClosure P Q A) = relativeClosure P Q A := by
  apply Subset.antisymm _ (relative_extensive _ _ _ inter_subset_left)
  intro x hx
  have hsub : relativeClosure P Q A ∪ Q ⊆ convexHull ℝ (A∪Q) :=
    union_subset inter_subset_right ((subset_union_right : Q ⊆ A∪Q).trans (subset_convexHull ℝ _))
  exact ⟨hx.1,convexHull_min hsub (convex_convexHull ℝ _) hx.2⟩

theorem extreme_of_generator {d : ℕ} (P Q A : Set (Fin d → ℝ))
    (hAfinite : A.Finite) (hQfinite : Q.Finite) (hA : A ⊆ P) (c : Fin d → ℝ) (hc : c∈A)
    (hn : c ∉ relativeClosure P Q (A \ {c})) :
    c ∉ relativeClosure P Q (relativeClosure P Q A \ {c}) := by
  classical
  let B := (A \ {c}) ∪ Q
  have hBfin : B.Finite := (hAfinite.subset sdiff_subset).union hQfinite
  have hnc : c ∉ convexHull ℝ B := fun h => hn ⟨hA hc,h⟩
  have heq : A ∪ Q = insert c B := by
    ext y
    by_cases hy : y=c <;> simp [B,hy,hc]
  by_cases hB : B.Nonempty
  · obtain ⟨f,u,hu,huc⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ B) (hBfin.isClosed_convexHull ℝ) hnc
    have hstrict (z : Fin d → ℝ) (hz : z ∈ convexHull ℝ (A∪Q)) (hne : z ≠ c) : f z < f c := by
      rw [heq,convexHull_insert hB] at hz
      obtain ⟨a,ha,y,hy,p,q,hp,hq,hpq,hz⟩ := mem_convexJoin.mp hz
      have hac : a=c := mem_singleton_iff.mp ha
      subst a
      have hqpos : 0<q := lt_of_le_of_ne hq (by
        intro h
        have hq0 : q=0 := h.symm
        have hp1 : p=1 := by linarith
        simp [hq0,hp1] at hz
        exact hne hz.symm)
      have hlt := mul_lt_mul_of_pos_left ((hu y hy).trans huc) hqpos
      rw [← hz,map_add,map_smul,map_smul]
      change p*f c + q*f y < f c
      nlinarith [congrArg (fun a : ℝ => a*f c) hpq]
    have hf : IsLinearMap ℝ f := ⟨f.map_add,f.map_smul⟩
    have hs : relativeClosure P Q A \ {c} ∪ Q ⊆ {z | f z < f c} := by
      intro z hz
      rcases hz with hleft | hright
      · exact hstrict z hleft.1.2 hleft.2
      · exact (hu z (subset_convexHull ℝ B (Or.inr hright))).trans huc
    intro habs
    exact (lt_irrefl (f c)) (convexHull_min hs (convex_halfSpace_lt hf (f c)) habs.2)
  · have hB0 : B = ∅ := Set.not_nonempty_iff_eq_empty.mp hB
    have hQ0 : Q = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx =>
      (show x ∉ (∅ : Set (Fin d → ℝ)) by simp) (hB0 ▸ (show x∈B from Or.inr hx)))
    have htotal : A∪Q = {c} := by rw [heq,hB0,insert_empty_eq]
    have hD0 : relativeClosure P Q A \ {c} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hxH := hx.1.2
      rw [htotal,convexHull_singleton] at hxH
      exact hx.2 hxH
    change c ∉ P ∩ convexHull ℝ ((relativeClosure P Q A \ {c}) ∪ Q)
    rw [hD0,hQ0,empty_union,convexHull_empty]
    simp

end AffineShrink
