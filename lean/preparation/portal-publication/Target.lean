import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (d : ℕ) (P Q : Set (Fin d → ℝ)),
    P.Finite → Q.Finite → P.Nonempty → Disjoint P (convexHull ℝ Q) →
    ∀ S : Set (Fin d → ℝ), S ⊆ P → 1 < S.ncard → S.ncard < P.ncard →
      let closedInGeometry : Set (Fin d → ℝ) → Prop :=
        fun A => P ∩ convexHull ℝ (A ∪ Q) = A
      let shrinkable : Prop :=
        (∀ G : Set (Fin d → ℝ),
          closedInGeometry G → G ∩ S ≠ S → closedInGeometry (G \ S)) ∧
        (∀ G H : Set (Fin d → ℝ),
          closedInGeometry G → closedInGeometry H → (G ∩ S).Nonempty →
          closedInGeometry (G \ S) → closedInGeometry ((G \ S) ∪ (H ∩ S)))
      let minimalSupport : (Fin d → ℝ) → Set (Fin d → ℝ) → Prop :=
        fun r C =>
          C ⊆ P \ {r} ∧ r ∈ convexHull ℝ (C ∪ Q) ∧
          ∀ D : Set (Fin d → ℝ), D ⊆ C → D ≠ C → r ∉ convexHull ℝ (D ∪ Q)
      shrinkable ↔
        ∀ (r : Fin d → ℝ) (C : Set (Fin d → ℝ)), r ∈ P → minimalSupport r C →
          (r ∈ S →
            (C ⊆ S ∨ (Disjoint C S ∧ S ⊆ convexHull ℝ (C ∪ Q)))) ∧
          (r ∉ S → (C ∩ S).Nonempty →
            ∃ s : Fin d → ℝ, C ∩ S = {s} ∧
              ∀ t : Fin d → ℝ, t ∈ S →
                r ∈ convexHull ℝ (((C \ {s}) ∪ {t}) ∪ Q))
