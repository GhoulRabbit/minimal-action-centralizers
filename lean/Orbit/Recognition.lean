import Orbit.Central
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Instances.Discrete
import Mathlib.Algebra.Group.Action.Defs

/-! The implication from separation of two-bit observations to the full centralizer.
Here the existence of a system with separation is a hypothesis. -/
namespace Orbit
noncomputable section

variable {P X : Type} [Group P] [TopologicalSpace X] [MulAction P X]

def Recognizes (s t : ℕ → P) (X : Type) [TopologicalSpace X] [MulAction P X] : Prop :=
  ∀ u v : X → Bool × Bool, Continuous u → Continuous v →
    (∀ x, ∃ y, ∀ i, v (s i • x) = u (t i • y)) → ∃ h : P, ∀ x, v x = u (h • x)

theorem translation (s t : ℕ → P) (b : X → Bool) (F : X → X)
    (test : Recognizes s t X)
    (cont : ∀ a : P, Continuous (fun x => b (a • x)))
    (dist : ∀ a c : P, (∀ x : X, b (a • x) = b (c • x)) → a = c)
    (sep : ∀ x y, (∀ a : P, b (a • x) = b (a • y)) → x = y)
    (hF : Continuous F) (he : ∀ i x, F (s i • x) = t i • F x) :
    ∃ h : P, ∀ x, F x = h • x := by
  have hb : Continuous b := by simpa using cont 1
  have local_pair : ∀ a : P, ∃ h : P, ∀ x,
      b (F x) = b (h • x) ∧ b (a • F x) = b (a • h • x) := by
    intro a
    let u := fun x : X => (b x, b (a • x))
    have hu : Continuous u := hb.prodMk (cont a)
    have names : ∀ x : X, ∃ y : X, ∀ i, (u ∘ F) (s i • x) = u (t i • y) := by
      intro x
      refine ⟨F x, fun i => ?_⟩
      simp only [Function.comp_apply,he]
    obtain ⟨h,hh⟩ := test u (u ∘ F) hu (hu.comp hF) names
    exact ⟨h, fun x => Prod.mk.inj (hh x)⟩
  obtain ⟨g,hg⟩ := local_pair 1
  refine ⟨g,fun x => sep (F x) (g • x) ?_⟩
  intro a
  obtain ⟨k,hk⟩ := local_pair a
  have eq : k = g := dist k g (fun y => (hk y).1.symm.trans (hg y).1)
  rw [← eq]
  exact (hk x).2

theorem detects_maps {G H : Type} [Group G] [Group H]
    (j : Subgroup.center G →* Subgroup.center H) (hj : Function.Injective j)
    [MulAction (Joint j) X] (nonemptyX : Nonempty X)
    (b : X → Bool) (ts : ℕ → G)
    (test : Recognizes (fun n => leftMap j (ts n)) (fun n => leftMap j (ts n)) X)
    (action : ∀ a : Joint j, Continuous (fun x : X => a • x))
    (hb : Continuous b)
    (dist : ∀ a c : Joint j, (∀ x : X, b (a • x) = b (c • x)) → a = c)
    (sep : ∀ x y, (∀ a : Joint j, b (a • x) = b (a • y)) → x = y)
    (free : ∀ (a c : Joint j) (x : X), a • x = c • x → a = c)
    (F : X → X) :
    (Continuous F ∧ ∀ g : G, ∀ x, F (leftMap j g • x) = leftMap j g • F x) ↔
    ∃! y : H, ∀ x : X, F x = rightMap j y • x := by
  obtain ⟨x₀⟩ := nonemptyX
  constructor
  · rintro ⟨hc,he⟩
    obtain ⟨k,hk⟩ := translation _ _ b F test (fun a => hb.comp (action a)) dist sep hc
      (fun i => he (ts i))
    have c : ∀ g, leftMap j g * k = k * leftMap j g := by
      intro g
      apply free _ _ x₀
      rw [mul_smul,mul_smul,← hk,← hk,he]
    obtain ⟨y,rfl⟩ := (exact_centralizer j hj k).mp c
    refine ⟨y,hk,?_⟩
    intro z hz
    exact right_injective j (free _ _ x₀ ((hz x₀).symm.trans (hk x₀)))
  · rintro ⟨y,hy,_⟩
    have eq : F = fun x : X => rightMap j y • x := funext hy
    rw [eq]
    refine ⟨action _,fun g x => ?_⟩
    change rightMap j y • leftMap j g • x = leftMap j g • rightMap j y • x
    rw [← mul_smul,← mul_smul,commute_maps]

end
end Orbit
