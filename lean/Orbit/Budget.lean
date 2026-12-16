import Orbit.Match

/-! Control the number of special sites and avoid every large partial matching at once. -/
open Finset

namespace Orbit
noncomputable section
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]

def marked (D : Finset K) (t : I → K) : Finset I :=
  univ.filter (fun i => t i ∈ D)

def excess (I : Type) [Fintype I] [DecidableEq I] (D : Finset K) (b : ℕ) : Finset (I → K) :=
  univ.filter (fun t => b ≤ (marked D t).card)

lemma excess_bound (D : Finset K) (b : ℕ) :
    (excess I D b).card * b * Fintype.card K ≤
    Fintype.card (I → K) * (Fintype.card I * D.card) := by
  let S := excess I D b
  let R := S.sigma (fun t => marked D t)
  have hb : S.card * b ≤ R.card := by
    change S.card * b ≤ (S.sigma (fun t => marked D t)).card
    rw [card_sigma]
    calc
      S.card * b = ∑ _t ∈ S, b := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]
      _ ≤ _ := by
        apply sum_le_sum
        intro t ht
        exact (mem_filter.mp ht).2
  let f : ((Σ _t : I → K, I) × K) → ((I → K) × I × K) :=
    fun p => (putTwo p.1.1 p.1.2 p.1.2 p.2, p.1.2, p.1.1 p.1.2)
  have hi : Function.Injective f := by
    rintro ⟨⟨t,i⟩,a⟩ ⟨⟨u,j⟩,c⟩ h
    change (putTwo t i i a, i, t i) = (putTwo u j j c, j, u j) at h
    obtain ⟨e,z⟩ := Prod.mk.inj h
    obtain ⟨ij,w⟩ := Prod.mk.inj z
    subst j
    have ac : a = c := by simpa [putTwo] using congrFun e i
    subst c
    have tu := recoverTwo t u i i a e w w
    subst u
    rfl
  have h : (R ×ˢ (univ : Finset K)).card ≤
      ((univ : Finset (I → K)) ×ˢ ((univ : Finset I) ×ˢ D)).card := by
    apply card_le_card_of_injOn f
    · rintro ⟨⟨t,i⟩,a⟩ hm
      have hx := (mem_product.mp hm).1
      have ht : i ∈ marked D t := (mem_sigma.mp hx).2
      exact mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_univ _,(mem_filter.mp ht).2⟩⟩
    exact hi.injOn
  simp only [card_product,card_univ] at h
  exact le_trans (Nat.mul_le_mul_right _ hb) h

lemma union_small (A B L K P Q M : ℕ)
    (hA : A * L ≤ M * P) (hB : B * K ≤ M * Q)
    (hb : P*K+Q*L < L*K) (hm : 0 < M) :
    A+B < M := by
  apply Nat.lt_of_mul_lt_mul_right (a := L*K) (b := A+B) (c := M)
  calc
    (A+B)*(L*K) = A*L*K+B*K*L := by ring
    _ ≤ M*P*K+M*Q*L := Nat.add_le_add (Nat.mul_le_mul_right _ hA) (Nat.mul_le_mul_right _ hB)
    _ = M*(P*K+Q*L) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left hb hm

/-- The uniform alphabet K has a set D of special labels. Off D every label can
be interpreted as the same basic patch. No probability or independence hypothesis. -/
theorem simultaneous [Nonempty K] {H : Type} (S : Finset H) (D : Finset K) (m b : ℕ)
    (E : H → Finset I) (r : H → I → I) (d : H → I → K)
    (hr : ∀ h ∈ S, Set.InjOn (r h) (↑(E h) : Set I))
    (hm : ∀ h ∈ S, 3*m ≤ (E h).card)
    (budget : (S.card * ((Fintype.card K)^2)^m) * (b*Fintype.card K) +
        (Fintype.card I * D.card) * ((Fintype.card K)^2+1)^m <
        ((Fintype.card K)^2+1)^m * (b*Fintype.card K)) :
    ∃ t : I → K, (marked D t).card < b ∧
       ∀ h ∈ S, ∃ i ∈ E h, t i = d h i ∧ t (r h i) = d h i := by
  let A := S.biUnion (fun h => misses (E h) (r h) (d h))
  let B := excess I D b
  have hA := many_misses_bound S m E r d hr hm
  rw [mul_comm _ (A.card), mul_comm _ (Fintype.card (I → K))] at hA
  have hB := excess_bound (I := I) D b
  rw [mul_assoc] at hB
  have hu : A.card + B.card < Fintype.card (I → K) :=
    union_small _ _ _ _ _ _ _ hA hB budget Fintype.card_pos
  obtain ⟨t,ht⟩ : ∃ t : I → K, t ∉ A ∪ B := by
    by_contra! h
    have hc := card_le_card (show (univ : Finset (I → K)) ⊆ A ∪ B from fun t _ => h t)
    rw [card_univ] at hc
    exact (not_lt.mpr (le_trans hc (card_union_le A B))) hu
  refine ⟨t, ?_, ?_⟩
  · by_contra! h
    exact ht (mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,h⟩)))
  · intro h hs
    by_contra! hn
    apply ht
    apply mem_union.mpr
    left
    refine mem_biUnion.mpr ⟨h,hs,(mem_misses _ _ _ _).mpr ?_⟩
    intro i hi hi'
    exact hn i hi hi'.1 hi'.2

end
end Orbit
