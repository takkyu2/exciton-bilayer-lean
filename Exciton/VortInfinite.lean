module

public import Exciton.VortPalette

/-! Absolute summability allows a successive single-site replacement for signed observables. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

open Real Filter
variable {U : Type} {B : ℕ} {D R : ℝ} {L : List (Packet N)} {f : Raw N → ℝ}
    {I : List (Point N)}

variable (d : Palette N U D R)


theorem Palette.nonneg (hc : d.checks I f) (hs : Summable (d.score I f)) :
    0 ≤ ∑' a, d.score I f a := by
  induction I generalizing f with
  | nil =>
    have : IsEmpty (Fin ([] : List (Point N)).length) := ⟨fun i => Fin.elim0 i⟩
    rw [tsum_fintype,Fintype.sum_subsingleton _ (fun _ => d.blank)]
    simp only [Palette.score,prod_of_isEmpty,sum_of_isEmpty,one_mul]
    exact hc
  | cons x I ih =>
    let g := fun (t : U) => d.score I (d.slice x t f)
    let F (p : U × (Fin I.length → U)) := d.weight p.1 * g p.1 p.2
    let e := Fin.consEquiv (fun _ : Fin (I.length+1) => U)
    have hv : d.score (x::I) f ∘ e = F := by
      funext a
      exact d.score_cons x I f a.1 a.2
    have hu : Summable F := hv ▸ e.summable_iff.mpr hs
    have he (t : U) : Summable (g t) :=
      (summable_mul_left_iff (d.pos t).ne').mp (hu.prod_factor t)
    have hz : g d.blank = d.score I f := d.score_zero x
    have hb : Summable (d.score I f) := hz ▸ he d.blank
    rw [Palette.checks] at hc
    let G (t : U) := ∑' a, g t a
    have ha (t : U) : (∑' a, F (t,a)) = d.weight t * G t := by
      unfold F G; exact tsum_mul_left (f:=g t) (a:=d.weight t)
    have h₀ : G d.blank = ∑' a, d.score I f a := by unfold G; rw [hz]
    have hh := hu.prod
    simp_rw [ha] at hh
    have hw : (∑' a, d.score (x::I) f a) = ∑' z, F z := by
      erw [← e.tsum_eq (d.score (x::I) f)]
      exact tsum_congr (congrFun hv)
    rw [hw,hu.tsum_prod]
    simp_rw [ha]
    refine d.toDraw.nonneg G hh ((ih hc.1 hb).trans h₀.ge) ?_
    intro t ht
    have hm := (he t).add (he (d.turn t))
    have hx := hb.add (hm.mul_left (exp (d.pay t)))
    have he' : d.score I (triSum (d.packet x t) f) = _ :=
      funext (d.score_tri x t f I)
    have hq := ih (hc.2 t ht) (by rw [he']; exact hx)
    rw [he',hb.tsum_add (hm.mul_left _),tsum_mul_left,(he t).tsum_add (he (d.turn t))] at hq
    rw [h₀]
    exact hq

end Exciton.Boreas.Vortex
