module

public import Exciton.VortCommon

/-! Two representatives of one integer face array differ by a pinned gradient and an integer winding. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Glaze MeasureTheory Filter Topology
variable {A : ι → ℝ} {Λ α : ℝ} {φ : Wind N → ℝ} {p w : Wind N} {l₀ : List (Wind N)}

variable {q : Faces N} {u v : Lines N} {b : Edges N}

section
omit [Fintype ι] [∀ i, NeZero (N i)]

theorem curl_sub (u v : Lines N) : curl (u-v) = curl u-curl v := by
  funext x i j
  simp only [curl,Pi.sub_apply]
  abel

omit [DecidableEq ι] in
theorem cast_add (u v : Lines N) : castLines (u+v) = castLines u + castLines v := by
  funext i x; simp [castLines]

theorem cast_delta (f : Point N → ℤ) :
    castLines (delta f) = delta (fun x => (f x:ℝ)) := by
  funext i x; simp [castLines,delta,diff]

omit [DecidableEq ι] in
theorem lift_level (A : ι → ℝ) (N : ι → ℕ) (Λ : ℝ) (k : ι → ℤ) :
    lift A Λ (level N k) 0 = winding A N Λ k := by
  apply wind_ext
  rintro (i|i|i) x <;> simp [level,lift,winding,flat,mul_div_assoc]

omit [DecidableEq ι] in
theorem winding_add (A : ι → ℝ) (N : ι → ℕ) (Λ : ℝ) (k j : ι → ℤ) :
    winding A N Λ (k+j) = winding A N Λ k + winding A N Λ j := by
  apply wind_ext
  rintro (i|i|i) x <;> simp [winding,flat,mul_add,add_div]

end

theorem represents.move (h : represents q b) (hu : curl u = q) :
    ∃ (k : ι → ℤ) (f : Point N → ℝ), b = castLines u + level N k + delta f := by
  obtain ⟨v,g,hv,rfl⟩ := h
  have hc := (curl_zero (v-u)).mp (by rw [curl_sub,hv,hu,sub_self])
  obtain ⟨f,_,he⟩ := hc.resolve
  let k := periods (v-u)
  obtain ⟨t,ht⟩ := stripe_level N k
  have ha : v = u + (stripe N k + delta f) := by rw [← he,add_sub_cancel]
  refine ⟨k,t + (fun x => (f x:ℝ)) + g,?_⟩
  rw [ha,cast_add,cast_add,ht,cast_delta,delta_add,delta_add]
  abel

theorem lifts.move {x : Raw N} (h : lifts A Λ x p) (hu : curl u = x.1) :
    ∃ k t, p = lift A Λ (castLines u) x.2 + winding A N Λ k + pinnedMap N A Λ t := by
  obtain ⟨b,hb,rfl⟩ := h
  obtain ⟨k,f,hf⟩ := hb.move hu
  refine ⟨k,restrict0 f,?_⟩
  rw [pinnedMap_apply,delta_extend_restrict,← lift_level,← lift_add,← lift_add,
    add_zero,add_zero,hf]

theorem anchored_translate (A : ι → ℝ) (Λ : ℝ) (f : Wind N → ℝ)
    (p : Wind N) (t : Pinned N ℝ) :
    anchored A Λ f (p + pinnedMap N A Λ t) = anchored A Λ f p := by
  unfold anchored
  have he := integral_add_right_eq_self (μ:=MeasureTheory.volume) (fun x => f (p + pinnedMap N A Λ x)) t
  simp only [map_add] at he
  convert he using 1
  congr 1; ext x; congr 1; abel

end Exciton.Boreas.Vortex
