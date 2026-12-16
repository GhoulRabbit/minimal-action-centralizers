import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Center

/-! The central product with both marked embeddings and its exact centralizer. -/
namespace Orbit
noncomputable section
open Subgroup

variable {G H : Type} [Group G] [Group H]
variable (j : center G →* center H)

def diag : center G →* (G × H) :=
  MonoidHom.mk' (fun z => (z.val,((j z)⁻¹).val)) (by
    intro x y
    apply Prod.ext
    · rfl
    · change ((j (x*y))⁻¹).val = ((j x)⁻¹ * (j y)⁻¹).val
      rw [map_mul,mul_inv_rev,mul_comm])

lemma central_diag (x : G × H) (z : center G) :
    x * diag j z = diag j z * x := by
  apply Prod.ext
  · exact (mem_center_iff.mp z.property) x.1
  · exact (mem_center_iff.mp ((j z)⁻¹).property) x.2

instance normal_diag : (diag j).range.Normal :=
  ⟨by
    intro n hn g
    obtain ⟨z,rfl⟩ := MonoidHom.mem_range.mp hn
    rw [central_diag, mul_assoc, mul_inv_cancel, mul_one]
    exact MonoidHom.mem_range.mpr ⟨z,rfl⟩⟩

abbrev Joint := (G × H) ⧸ (diag j).range

def leftMap : G →* Joint j :=
  (QuotientGroup.mk' (diag j).range).comp (MonoidHom.mk'
    (fun g : G => (g,(1 : H))) (by intro a b; simp))

def rightMap : H →* Joint j :=
  (QuotientGroup.mk' (diag j).range).comp (MonoidHom.mk'
    (fun h : H => ((1 : G),h)) (by intro a b; simp))

lemma left_injective (hj : Function.Injective j) : Function.Injective (leftMap j) := by
  intro x y he
  have h : ((x,(1 : H)) : G × H)⁻¹ * (y,1) ∈ (diag j).range :=
    QuotientGroup.eq.mp he
  obtain ⟨z,hz⟩ := MonoidHom.mem_range.mp h
  have h1 : z.val = x⁻¹*y := congrArg Prod.fst hz
  have h2 : ((j z)⁻¹).val = (1 : H)⁻¹ * 1 := congrArg Prod.snd hz
  have hjz : j z = 1 := by
    apply inv_eq_one.mp
    apply Subtype.ext
    simpa using h2
  have hz1 : z = 1 := hj (hjz.trans (map_one j).symm)
  exact inv_mul_eq_one.mp (h1.symm.trans (congrArg Subtype.val hz1))

lemma right_injective : Function.Injective (rightMap j) := by
  intro x y he
  have h : (((1 : G),x) : G × H)⁻¹ * (1,y) ∈ (diag j).range :=
    QuotientGroup.eq.mp he
  obtain ⟨z,hz⟩ := MonoidHom.mem_range.mp h
  have h1 : z.val = (1 : G)⁻¹*1 := congrArg Prod.fst hz
  have h2 : ((j z)⁻¹).val = x⁻¹*y := congrArg Prod.snd hz
  have hz1 : z = 1 := Subtype.ext (by simpa using h1)
  rw [hz1,map_one,inv_one] at h2
  exact inv_mul_eq_one.mp h2.symm

lemma mark (z : center G) : leftMap j z.val = rightMap j (j z).val := by
  change ((↑(z.val,(1 : H))) : Joint j) = ↑((1 : G),(j z).val)
  apply QuotientGroup.eq.mpr
  apply MonoidHom.mem_range.mpr
  refine ⟨z⁻¹, ?_⟩
  apply Prod.ext
  · change z.val⁻¹ = z.val⁻¹ * 1
    rw [mul_one]
  · change ((j z⁻¹)⁻¹).val = (1 : H)⁻¹ * (j z).val
    rw [map_inv, inv_inv,inv_one,one_mul]

lemma commute_maps (x : G) (y : H) :
    leftMap j x * rightMap j y = rightMap j y * leftMap j x := by
  let q := QuotientGroup.mk' (diag j).range
  change q (x,1) * q (1,y) = q (1,y) * q (x,1)
  rw [← map_mul,← map_mul]
  simp

lemma covers (a : Joint j) : ∃ x : G, ∃ y : H, a = leftMap j x * rightMap j y := by
  obtain ⟨⟨x,y⟩,rfl⟩ := QuotientGroup.mk'_surjective (diag j).range a
  refine ⟨x,y,?_⟩
  let q := QuotientGroup.mk' (diag j).range
  change q (x,y) = q (x,1) * q (1,y)
  rw [← map_mul]
  simp

theorem exact_centralizer (hj : Function.Injective j) (a : Joint j) :
    (∀ g, leftMap j g * a = a * leftMap j g) ↔ ∃ y : H, a = rightMap j y := by
  constructor
  · intro h
    obtain ⟨x,y,rfl⟩ := covers j a
    have hx : x ∈ center G := by
      apply mem_center_iff.mpr
      intro g
      apply left_injective j hj
      rw [map_mul,map_mul]
      have he := h g
      rw [mul_assoc, ← commute_maps, ← mul_assoc, ← mul_assoc] at he
      exact mul_right_cancel he
    refine ⟨(j ⟨x,hx⟩).val * y,?_⟩
    rw [map_mul,← mark]
  · rintro ⟨y,rfl⟩ g
    exact commute_maps j g y

end
end Orbit
