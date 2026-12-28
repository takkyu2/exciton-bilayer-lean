module

public import Exciton.BorealSheet

/-! Adjoin one generator to an ordered frame, skipping a dependent direction. -/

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

variable {J : Type} {F₀ : J → E} {s₀ t₀ : Finset J}


theorem Frame.perp (h : Frame l) (x : E) (ha : a ∈ l) : dot a (cap l x) = 0 := by
  rw [cap_apply,map_sub,dot_cov,h.fix ha,sub_self]

theorem Frame.extend (h : Frame l) (ha : ‖a‖ = 1) (he : ∀ b ∈ l, dot b a = 0) :
    Frame (l++[a]) := by
  refine ⟨fun c hc => ?_,List.pairwise_append.mpr ⟨h.orth,by simp,?_⟩⟩
  · rcases List.mem_append.mp hc with hc|hc
    · exact h.unit _ hc
    rwa [List.mem_singleton.mp hc]
  exact fun b hb c hc => by rw [List.mem_singleton.mp hc]; exact he _ hb

variable [DecidableEq J]

theorem Sheet.insert (h : Sheet F₀ s₀ l) (i : J) :
    ∃ m, m.length ≤ 1 ∧ Sheet F₀ (Insert.insert i s₀) (l++m) := by
  let x := F₀ i
  let y := cap l x
  by_cases hy : y = 0
  · have hh : cov l (F₀ i) = F₀ i := (sub_eq_zero.mp hy).symm
    refine ⟨[],by simp,?_⟩
    rw [List.append_nil]
    refine ⟨h.frame,fun j hj => ?_,fun M hm => h.span M fun j hj => hm j (mem_insert_of_mem hj)⟩
    rcases mem_insert.mp hj with rfl|hj
    · exact hh
    exact h.fix _ hj
  let a := ‖y‖⁻¹ • y
  have ha : ‖a‖ = 1 := by
    rw [show a = ‖y‖⁻¹ • y from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  have he : ∀ b ∈ l, dot b a = 0 := fun b hb => by
    rw [show a = ‖y‖⁻¹ • y from rfl,map_smul,h.frame.perp x hb,smul_zero]
  have hf := h.frame.extend ha he
  refine ⟨[a],by simp,hf,fun j hj => ?_,fun M hm => ?_⟩
  · suffices cap (l++[a]) (F₀ j) = 0 from (sub_eq_zero.mp this).symm
    rw [← hf.cap_split]
    rcases mem_insert.mp hj with rfl|hj
    · have ht : y = ‖y‖ • a := (smul_inv_smul₀ (norm_ne_zero_iff.mpr hy) y).symm
      change cap [a] y = 0
      rw [ht,map_smul,cap_one,dot_self,ha,one_pow,one_smul,sub_self,smul_zero]
    rw [cap_apply l,h.fix _ hj,sub_self,map_zero]
  have hm' := fun j hj => hm j (mem_insert_of_mem hj)
  intro b hb
  rcases List.mem_append.mp hb with hb|hb
  · exact h.span M hm' b hb
  rw [List.mem_singleton.mp hb]
  exact M.smul_mem _ (M.sub_mem (hm i (mem_insert_self ..)) (h.cov_in hm' _))

end Exciton.Glaze
