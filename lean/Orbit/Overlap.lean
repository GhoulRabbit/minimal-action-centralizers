import Orbit.Budget
import Mathlib.Algebra.Group.Basic

/-! Specialize the counting argument to two lists of translates, including collisions
with the same input and output index. -/

open Finset
namespace Orbit
noncomputable section
variable {I K G : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    [Group G] [DecidableEq G]

def rows (s t : I → G) (D : Finset G) (h : G) : Finset I :=
  univ.filter (fun i => ∃ j : I, ∃ d ∈ D, t i * h = d * s j)

def offsets (s t : I → G) (D : Finset G) : Finset G :=
  ((univ : Finset I) ×ˢ ((univ : Finset I) ×ˢ D)).image
    (fun a => (t a.1)⁻¹ * (a.2.2 * s a.2.1))

omit [DecidableEq I] in
lemma offsets_card (s t : I → G) (D : Finset G) :
    (offsets s t D).card ≤ Fintype.card I * (Fintype.card I * D.card) := by
  unfold offsets
  apply le_trans card_image_le
  simp only [card_product,card_univ,le_refl]

omit [DecidableEq I] in
lemma offset_of_rows (s t : I → G) (D : Finset G) (h : G)
    (hn : 0 < (rows s t D h).card) : h ∈ offsets s t D := by
  obtain ⟨i,hi⟩ := card_pos.mp hn
  obtain ⟨j,d,hd,e⟩ := (mem_filter.mp hi).2
  apply mem_image.mpr
  refine ⟨(i,j,d),mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_univ _,hd⟩⟩,?_⟩
  change (t i)⁻¹ * (d * s j) = h
  rw [← e,inv_mul_cancel_left]

def revApart (t : I → G) (D : Finset G) : Prop :=
  ∀ i j, ∀ d ∈ D, ∀ e ∈ D, d⁻¹ * t i = e⁻¹ * t j → i = j

omit [Fintype I] [DecidableEq I] [DecidableEq G] in
lemma back {t : I → G} {D : Finset G} (ha : revApart t D)
    {i j : I} {d e h x : G} (hd : d ∈ D) (he : e ∈ D)
    (hi : t i * h = d * x) (hj : t j * h = e * x) : i = j := by
  apply ha i j d hd e he
  apply mul_right_cancel (b := h)
  rw [mul_assoc,mul_assoc,hi,hj,inv_mul_cancel_left,inv_mul_cancel_left]

theorem sparse_hitting [Nonempty K] (s t : I → G) (D : Finset G) (code : G → K)
    (ht : revApart t D) (m b : ℕ) (hm : 0 < m)
    (budget : (Fintype.card I * (Fintype.card I * D.card) * ((Fintype.card K)^2)^m) *
        (b*Fintype.card K) + (Fintype.card I * D.card) * ((Fintype.card K)^2+1)^m <
        ((Fintype.card K)^2+1)^m * (b*Fintype.card K)) :
    ∃ τ : I → K, (marked (D.image code) τ).card < b ∧
      ∀ h : G, 3*m ≤ (rows s t D h).card →
        ∃ i j : I, ∃ d ∈ D, t i * h = d * s j ∧ τ i = code d ∧ τ j = code d := by
  classical
  let E := rows s t D
  let S := (offsets s t D).filter (fun h => 3*m ≤ (E h).card)
  have hSc := le_trans (card_le_card (filter_subset (fun h => 3*m ≤ (E h).card)
      (offsets s t D))) (offsets_card s t D)
  have hx : ∀ (h : G) (i : I), ∃ j : I, ∃ d : G, i ∈ E h → d ∈ D ∧ t i*h = d*s j := by
    intro h i
    by_cases hi : i ∈ E h
    · obtain ⟨j,d,hd,e⟩ := (mem_filter.mp hi).2
      exact ⟨j,d,fun _ => ⟨hd,e⟩⟩
    · exact ⟨i,1,fun hn => (hi hn).elim⟩
  choose r d hr using hx
  have inj : ∀ h ∈ S, Set.InjOn (r h) (↑(E h) : Set I) := by
    intro h _ i hi j hj eq
    have h1 := hr h i hi
    have h2 := hr h j hj
    rw [eq] at h1
    exact back ht h1.1 h2.1 h1.2 h2.2
  have hbudget :
      S.card * ((Fintype.card K)^2)^m * (b*Fintype.card K) +
      (Fintype.card I * (D.image code).card) * ((Fintype.card K)^2+1)^m <
      ((Fintype.card K)^2+1)^m * (b*Fintype.card K) := by
    apply lt_of_le_of_lt _ budget
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hSc))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ card_image_le))
  obtain ⟨τ,hτ,hp⟩ := simultaneous S (D.image code) m b E r (fun h i => code (d h i))
    inj (fun _ hh => (mem_filter.mp hh).2) hbudget
  refine ⟨τ,hτ,?_⟩
  intro h hh
  have hS : h ∈ S := mem_filter.mpr ⟨offset_of_rows s t D h (by omega),hh⟩
  obtain ⟨i,hi,a,c⟩ := hp h hS
  exact ⟨i,r h i,d h i,(hr h i hi).1,(hr h i hi).2,a,c⟩

def spill (s t : I → G) (D : Finset G) (h : G) (J : Finset I) : Finset I :=
  J.biUnion (fun j => univ.filter (fun i => ∃ d ∈ D, t i * h = d * s j))

lemma spill_card (s t : I → G) (D : Finset G) (h : G) (J : Finset I)
    (ht : revApart t D) : (spill s t D h J).card ≤ J.card := by
  let W := fun j => univ.filter (fun i => ∃ d ∈ D, t i * h = d * s j)
  have hW : ∀ j ∈ J, (W j).card ≤ 1 := by
    intro j _
    apply card_le_one.mpr
    intro i hi l hl
    obtain ⟨d,hd,he⟩ := (mem_filter.mp hi).2
    obtain ⟨e,hf,hg⟩ := (mem_filter.mp hl).2
    exact back ht hd hf he hg
  exact le_trans (card_biUnion_le_card_mul J W 1 hW) (by simp)

omit [Fintype K] in
/-- Count the large-footprint losses, the preservation losses and the ordinary collisions
separately. On a matched pair the output at the tested site sees the prescribed label. -/
theorem eliminate {A : Type} (s t : I → G) (D L : Finset G) (h : G) (code : G → K)
    (ht : revApart t L) (τ : I → K) (m : ℕ)
    (hit : 3*m ≤ (rows s t D h).card →
        ∃ i j : I, ∃ d ∈ D, t i * h = d * s j ∧ τ i = code d ∧ τ j = code d)
    (good lost : Finset I)
    (bound : lost.card + (marked (D.image code) τ).card + 3*m ≤ good.card)
    (out w : I → A)
    (blocked : ∀ i ∈ good, out i = w i → i ∈ lost ∨
      i ∈ spill s t L h (marked (D.image code) τ) ∨ i ∈ rows s t D h)
    (different : ∀ i j, ∀ d ∈ D, t i * h = d * s j → τ j = code d → τ i = code d →
      out i ≠ w i) :
    ∃ i, out i ≠ w i := by
  by_contra! hall
  let W := spill s t L h (marked (D.image code) τ)
  have inc : good ⊆ (lost ∪ W) ∪ rows s t D h := by
    intro i hi
    rcases blocked i hi (hall i) with a | c | e
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl a)))
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr c)))
    · exact mem_union.mpr (.inr e)
  have hc := card_le_card inc
  have h1 := card_union_le (lost ∪ W) (rows s t D h)
  have h2 := card_union_le lost W
  have h3 : W.card ≤ (marked (D.image code) τ).card := spill_card s t L h _ ht
  obtain ⟨i,j,d,hd,eq,u,v⟩ := hit (by omega)
  exact different i j d hd eq v u (hall i)

end
end Orbit
