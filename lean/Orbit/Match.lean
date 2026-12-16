import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Finset

/-! Finite switching for the collision argument. Each edge starts at its own index.
The right endpoints need only be injective on the displayed set of edges. -/

namespace Orbit
noncomputable section
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]

def putTwo (t : I → K) (i j : I) (c : K) : I → K :=
  fun a => if a = i ∨ a = j then c else t a

omit [Fintype I] [Fintype K] [DecidableEq K] in
lemma recoverTwo (t u : I → K) (i j : I) (c : K)
    (he : putTwo t i j c = putTwo u i j c) (hi : t i = u i) (hj : t j = u j) :
    t = u := by
  funext a
  by_cases h : a = i ∨ a = j
  · rcases h with rfl | rfl
    · exact hi
    · exact hj
  · simpa [putTwo, h] using congrFun he a

def misses (E : Finset I) (r : I → I) (d : I → K) : Finset (I → K) :=
  univ.filter (fun t => ∀ i ∈ E, ¬(t i = d i ∧ t (r i) = d i))

lemma mem_misses (E : Finset I) (r : I → I) (d t : I → K) :
    t ∈ misses E r d ↔ ∀ i ∈ E, ¬(t i = d i ∧ t (r i) = d i) := by
  simp only [misses, mem_filter, mem_univ, true_and]

def rest (E : Finset I) (r : I → I) (a : I) : Finset I :=
  E.filter (fun i => i ≠ a ∧ i ≠ r a ∧ r i ≠ a)

omit [Fintype I] in
lemma rest_card (E : Finset I) (r : I → I) (a : I) (hr : Set.InjOn r (↑E : Set I)) :
    E.card ≤ (rest E r a).card + 3 := by
  let P := E.filter (fun i => r i = a)
  have hp : P.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have hi' := mem_filter.mp hi
    have hj' := mem_filter.mp hj
    exact hr hi'.1 hj'.1 (hi'.2.trans hj'.2.symm)
  have hs : E ⊆ insert a (insert (r a) (rest E r a ∪ P)) := by
    intro i hi
    by_cases h : i = a
    · exact mem_insert.mpr (.inl h)
    by_cases k : i = r a
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inl k)))
    apply mem_insert.mpr
    right
    apply mem_insert.mpr
    right
    apply mem_union.mpr
    by_cases l : r i = a
    · exact .inr (mem_filter.mpr ⟨hi,l⟩)
    exact .inl (mem_filter.mpr ⟨hi,h,k,l⟩)
  have h := card_le_card hs
  have h1 := card_insert_le a (insert (r a) (rest E r a ∪ P))
  have h2 := card_insert_le (r a) (rest E r a ∪ P)
  have h3 := card_union_le (rest E r a) P
  omega

lemma switch (E : Finset I) (r : I → I) (d : I → K) (a : I) (ha : a ∈ E)
    (hr : Set.InjOn r (↑E : Set I)) :
    ((Fintype.card K)^2+1) * (misses E r d).card ≤
       (Fintype.card K)^2 * (misses (rest E r a) r d).card := by
  let B := misses E r d
  let C := misses (rest E r a) r d
  have hs : B ⊆ C := by
    intro t ht
    rw [mem_misses] at ht ⊢
    intro i hi
    exact ht i (mem_filter.mp hi).1
  let f := fun t : I → K => (putTwo t a (r a) (d a), t a, t (r a))
  have ht : B.card ≤ ((C \ B) ×ˢ (univ ×ˢ (univ : Finset K) : Finset (K × K))).card := by
    apply card_le_card_of_injOn f
    · intro t h
      refine mem_product.mpr ⟨mem_sdiff.mpr ⟨?_, ?_⟩, mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩
      · apply (mem_misses _ _ _ _).mpr
        intro i hi
        obtain ⟨hiE, hi1, hi2, hi3⟩ := mem_filter.mp hi
        have hi4 : r i ≠ r a := fun e => hi1 (hr hiE ha e)
        have nh := (mem_misses _ _ _ _).mp h i hiE
        simpa [f, putTwo, hi1,hi2,hi3,hi4] using nh
      · intro hB
        have hn := (mem_misses _ _ _ _).mp hB a ha
        exact hn (by simp [f,putTwo])
    · intro t _ u _ e
      have he := Prod.mk.inj e
      exact recoverTwo t u a (r a) (d a) he.1 (Prod.mk.inj he.2).1 (Prod.mk.inj he.2).2
  rw [card_product,card_product,card_univ] at ht
  have hh := card_sdiff_add_card_eq_card hs
  change ((Fintype.card K)^2+1) * B.card ≤ (Fintype.card K)^2 * C.card
  rw [← hh]
  nlinarith only [ht]

lemma misses_bound (m : ℕ) (E : Finset I) (r : I → I) (d : I → K)
    (hr : Set.InjOn r (↑E : Set I)) (hm : 3*m ≤ E.card) :
    ((Fintype.card K)^2+1)^m * (misses E r d).card ≤
      ((Fintype.card K)^2)^m * Fintype.card (I → K) := by
  induction m generalizing E with
  | zero =>
    simp only [pow_zero, one_mul]
    exact card_le_univ _
  | succ m ih =>
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < E.card by omega)
    have hrest := rest_card E r a hr
    have hsub : rest E r a ⊆ E := filter_subset _ _
    have hre : Set.InjOn r (↑(rest E r a) : Set I) := hr.mono hsub
    have hh := ih (rest E r a) hre (by omega)
    let k := (Fintype.card K)^2
    calc
      _ = (k+1)^m * ((k+1)*(misses E r d).card) := by rw [pow_succ,mul_assoc]
      _ ≤ (k+1)^m * (k * (misses (rest E r a) r d).card) :=
        Nat.mul_le_mul_left _ (switch E r d a ha hr)
      _ = k * ((k+1)^m * (misses (rest E r a) r d).card) := by ring
      _ ≤ k * (k^m * Fintype.card (I → K)) := Nat.mul_le_mul_left _ hh
      _ = _ := by dsimp [k]; ring

lemma many_misses_bound {H : Type} (S : Finset H) (m : ℕ)
    (E : H → Finset I) (r : H → I → I) (d : H → I → K)
    (hr : ∀ h ∈ S, Set.InjOn (r h) (↑(E h) : Set I))
    (hm : ∀ h ∈ S, 3*m ≤ (E h).card) :
    ((Fintype.card K)^2+1)^m *
      (S.biUnion (fun h => misses (E h) (r h) (d h))).card ≤
       S.card * ((Fintype.card K)^2)^m * Fintype.card (I → K) := by
  let T := fun h => misses (E h) (r h) (d h)
  let k := (Fintype.card K)^2
  calc
    _ ≤ (k+1)^m * ∑ h ∈ S, (T h).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ h ∈ S, (k+1)^m * (T h).card := by rw [mul_sum]
    _ ≤ ∑ _h ∈ S, k^m * Fintype.card (I → K) := by
      apply sum_le_sum
      intro h hs
      exact misses_bound m (E h) (r h) (d h) (hr h hs) (hm h hs)
    _ = _ := by rw [sum_const,nsmul_eq_mul, Nat.cast_id,← mul_assoc]

end
end Orbit
