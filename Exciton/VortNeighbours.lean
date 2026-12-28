module

public import Exciton.VortPack

/-! Count discarded neighbours along an arbitrary tour without minimizing a covering number. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


def closeTo (Z X : Finset (Point N)) (r : ℕ) :=
  ∀ z ∈ Z, ∃ x ∈ X, distance x z ≤ 256*r

theorem tour.neighbours (hx : tour X l) (hs : sparse Z r) (hr : 0 < r)
    (hd : Fintype.card ι ≤ 3) (hc : closeTo Z X r) :
    Z.card ≤ (l / r + 1) * 1027^3 := by
  classical
  obtain ⟨f,hf⟩ := hx
  choose! a ha hb using hc
  let key (z) := f (a z)/r
  have hk (z) (hz : z ∈ Z) : key z ∈ range (l/r+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hf.1 _ (ha z hz))))
  have hh (k : ℕ) : (Z.filter (fun z => key z = k)).card ≤ 1027^3 := by
    set W := Z.filter (fun z => key z = k)
    rcases W.eq_empty_or_nonempty with he|⟨u,hu⟩
    · simp [he]
    have ht : sparse W r := fun x h y g => hs x (mem_filter.mp h).1 y (mem_filter.mp g).1
    refine ht.box hr hd (o:=u) ?_
    intro z hz
    obtain ⟨hu₁,hu₂⟩ := mem_filter.mp hu
    obtain ⟨hz₁,hz₂⟩ := mem_filter.mp hz
    have h₀ : f (a z)/r = f (a u)/r := hz₂.trans hu₂.symm
    have h₁ := quotient_width hr h₀
    have h₂ := quotient_width hr h₀.symm
    have h₃ := hf.2 _ (ha z hz₁) _ (ha u hu₁)
    have h₄ := hf.2 _ (ha u hu₁) _ (ha z hz₁)
    rw [rev (a z) (a u)] at h₃
    have h₅ := tri u (a u) z
    rw [rev u (a u)] at h₅
    have := tri (a u) (a z) z
    have := hb u hu₁
    have := hb z hz₁
    omega
  have hu := sum_le_sum (s:=range (l/r+1)) (fun k _ => hh k)
  have he := sum_fiberwise_of_maps_to hk (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one,card_range] at hu he
  rwa [he] at hu

end Exciton.Boreas.Vortex
