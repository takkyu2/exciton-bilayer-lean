module

public import Exciton.MedialWalk

/-! Control the degree and the translates of a chosen intermediate site, uniformly in the number of cells. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Medial

open Magnet Spread Cold Weak Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : ι → ℕ} [∀ i, NeZero (S i)]
    {p m k : ℕ} {t U ρ ω : ℝ}

omit [Fintype ι] [∀ i, NeZero (S i)] in
theorem translate (x y : Point S) (j : ι × Fin p) (t : ℝ) :
    replica (network S p t) (x,some j) (y,some j) := by
  let e := Equiv.addLeft (y-x)
  refine ⟨Equiv.prodCongr e (Equiv.refl _), Equiv.prodCongr e (Equiv.refl _),?_,?_⟩
  · refine ⟨fun _ => rfl,?_,fun _ => rfl⟩
    rintro ⟨z,⟨i,a⟩,b⟩
    cases b
    · rfl
    exact Prod.ext (add_assoc _ _ _) rfl
  simp [e]

theorem orbit_cover (hs : ∀ i, 3 ≤ S i) (p : ℕ) (t : ℝ) :
    RecurrentOrbit (network S p t) (middle S p) 4 := by
  rintro ⟨z,_|j⟩ hz x y
  · simp at hz
  by_cases h : x.1 = y.1
  · refine ⟨(x.1,some j),by simp,(tip (y.1,j.1),some j),by simp,?_,
      translate _ _ _ _,translate _ _ _ _,(departure x t j).mono (by decide),across y t j⟩
    intro he
    exact Torus.proper hs (0:Edge S → ℝ) (y.1,j.1) ((Prod.mk.inj he).1.symm.trans h)
  exact ⟨(x.1,some j),by simp,(y.1,some j),by simp,fun he => h (Prod.mk.inj he).1,
    translate _ _ _ _,translate _ _ _ _,(departure x t j).mono (by decide),
    (departure y t j).mono (by decide)⟩

theorem degree (S : ι → ℕ) [∀ i, NeZero (S i)] (p : ℕ) (t : ℝ) :
    Sparse (network S p t) univ (Fintype.card ι*p*2) := by
  intro z
  have hi : Set.InjOn (fun e : Wire S p => e.2) (atEnds (network S p t) univ z : Set (Wire S p)) := by
    rintro ⟨x,j,b⟩ hx ⟨y,i,c⟩ hy he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have ha := (mem_filter.mp hx).2
    have hb := (mem_filter.mp hy).2
    simp only [network] at ha hb
    rcases ha with rfl|rfl
    · cases b
      · simp at hb; rw [hb]
      simp at hb
      rw [tip_inj j.1 hb]
    simp at hb
    rw [hb]
  have hu := card_le_univ ((atEnds (network S p t) univ z).image Prod.snd)
  rwa [card_image_of_injOn hi,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool] at hu

end Medial

end Exciton
