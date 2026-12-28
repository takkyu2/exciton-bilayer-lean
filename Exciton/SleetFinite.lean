module

public import Exciton.SleetPool

/-! Each successive integration is finite, including sums of translated weights. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

variable {l m : List E}

def Admits : List E → (E → ℝ) → Prop
  | [], _ => True
  | a::l, u => (∀ x, Integrable (fun t : ℝ => u (x+t • a))) ∧
      Admits l (fun x => ∫ t : ℝ, u (x+t • a))

theorem Admits.precomp (h : Admits l f) (hb : ∀ a ∈ l, B a = a) (w : E) :
    Admits l (fun y => f (B y+w)) := by
  induction l generalizing f with
  | nil => trivial
  | cons a l ih =>
    have he (y : E) (t : ℝ) : B (y+t • a)+w = (B y+w)+t • a := by
      rw [map_add,map_smul,hb a List.mem_cons_self]
      abel
    rw [Admits] at h ⊢
    simp only [he]
    exact ⟨fun y => h.1 _,ih h.2 (fun b hh => hb b (List.mem_cons_of_mem _ hh))⟩

theorem Admits.translate (h : Admits l f) (w : E) : Admits l (fun y => f (y+w)) :=
  h.precomp (B:=LinearMap.id) (fun _ _ => rfl) w

theorem Admits.cap (h : Admits l f) (hb : ∀ a ∈ l, B a = a) :
    Admits l (fun y => f (B y)) := by
  simpa only [add_zero] using h.precomp hb 0

theorem pool_mul (l : List E) (k : ℝ) (f : E → ℝ) (x : E) :
    pool l (fun y => k*f y) x = k*pool l f x := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    simp only [pool,integral_const_mul]
    exact ih _

theorem Admits.scale (h : Admits l f) (k : ℝ) :
    Admits l (fun y => k*f y) := by
  induction l generalizing f with
  | nil => trivial
  | cons a l ih =>
    rw [Admits] at h ⊢
    simp only [integral_const_mul]
    exact ⟨fun x => (h.1 x).const_mul k,ih h.2⟩

variable {I : Type} {u : I → E → ℝ} {S : Finset I}

theorem adm_sum (h : ∀ i ∈ S, Admits l (u i)) :
    Admits l (fun x => ∑ i ∈ S, u i x) ∧
      ∀ x, pool l (fun y => ∑ i ∈ S, u i y) x = ∑ i ∈ S, pool l (u i) x := by
  induction l generalizing u with
  | nil => exact ⟨trivial,fun _ => rfl⟩
  | cons a l ih =>
    simp only [Admits,pool] at h ⊢
    have he (x : E) : (∫ t : ℝ, ∑ i ∈ S, u i (x+t • a)) =
        ∑ i ∈ S, ∫ t : ℝ, u i (x+t • a) :=
      integral_finsetSum S (fun i hi => (h i hi).1 x)
    simp only [he]
    have hu := ih (u:=fun i x => ∫ t : ℝ, u i (x+t • a)) (fun i hi => (h i hi).2)
    exact ⟨⟨fun x => integrable_finsetSum S (fun i hi => (h i hi).1 x),hu.1⟩,hu.2⟩

theorem Admits.append (h : Admits l f) (hh : Admits m (pool l f)) :
    Admits (l++m) f := by
  induction l generalizing f with
  | nil => exact hh
  | cons a l ih =>
    rw [Admits] at h
    rw [List.cons_append,Admits]
    exact ⟨h.1,ih h.2 hh⟩

theorem pool_append (l m : List E) (f : E → ℝ) (x : E) :
    pool (l++m) f x = pool m (pool l f) x := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => exact ih _

end Exciton.Glaze
