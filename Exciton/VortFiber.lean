module

public import Exciton.VortColor

/-! The fiber of the curl map is indexed exactly once by windings and pinned integer potentials. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

variable {C : Type}

abbrev Codes (N : ι → ℕ) := (ι → ℤ) × Pinned N ℤ

def sew (u : Lines N) (z : Codes N) := u + (stripe N z.1 + delta (extend z.2))

def labelOf (u : Lines N × Coloring N C) := (curl u.1,u.2)

abbrev SectionAt (x : Faces N × Coloring N C) := ↥(labelOf ⁻¹' ({x} : Set (Faces N × Coloring N C)))

variable {u : Lines N} {q : Faces N}

omit [∀ i, NeZero (N i)] in
theorem sew_curl (u : Lines N) (z : Codes N) : curl (sew u z) = curl u := by
  rw [sew,curl_add,curl_add,(curl_zero _).mpr (closed_stripe N z.1),
    (curl_zero _).mpr (closed_delta _),zero_add,add_zero]

theorem sew_inj (u : Lines N) : Function.Injective (sew u) := by
  intro x y h
  have he := period_unique (add_left_cancel h) (by simp)
  exact Prod.ext he.1 (by simpa using congrArg restrict0 he.2)

theorem sew_all (u v : Lines N) (h : curl v = curl u) :
    ∃ z, sew u z = v := by
  have he := (curl_zero (v-u)).mp (by rw [curl_sub,h,sub_self])
  obtain ⟨f,_,hf⟩ := he.resolve
  refine ⟨(periods (v-u),restrict0 f),?_⟩
  change u + (stripe N (periods (v-u)) + delta (extend (restrict0 f))) = _
  rw [delta_extend_restrict,← hf,add_sub_cancel]

def threading (x : Faces N × Coloring N C) (h : curl u = x.1) :
    Codes N ≃ SectionAt x := by
  let v : Codes N → SectionAt x := fun z => ⟨(sew u z,x.2),by
    change (curl (sew u z),x.2) = x
    rw [sew_curl,h]⟩
  refine Equiv.ofBijective v ⟨fun _ _ hh => sew_inj u (congrArg (fun a => a.val.1) hh),?_⟩
  intro a
  have ha : (curl a.val.1,a.val.2) = x := a.property
  obtain ⟨z,hz⟩ := sew_all u a.val.1 ((congrArg Prod.fst ha).trans h.symm)
  exact ⟨z,Subtype.ext (Prod.ext hz (congrArg Prod.snd ha).symm)⟩

theorem threading_apply (x : Faces N × Coloring N C) (h : curl u = x.1) (z) :
    (threading x h z).val = (sew u z,x.2) := rfl

end Exciton.Boreas.Vortex
